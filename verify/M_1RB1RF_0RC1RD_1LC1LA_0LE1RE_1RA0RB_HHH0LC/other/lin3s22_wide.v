From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s9_blk.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem okW_critF u z r : NF u -> okW (z :: r) -> z <> pA ->
  sD (u ++ z :: r) + 7 <= 4 ^ N.of_nat (S (length r)) -> okW (u ++ z :: r).
Proof.
  intros Hn Hok Hz.
  induction u as [|y u IH]; intro Hs; [exact Hok|].
  inversion Hn as [|? ? Hy Hn']; subst.
  cbn [app okW]. split.
  - apply IH; [exact Hn'|]. pose proof (sD_suffix [y] (u ++ z :: r)). cbn [app] in *. lia.
  - destruct y; try exact I; cbn in Hy; try discriminate.
    pose proof (T_rel (u ++ z :: r)) as ET.
    rewrite Tv_app in ET. cbn [Tv length] in ET.
    set (A := 4 ^ N.of_nat (S (length r))) in *.
    set (B := 4 ^ N.of_nat (S (length u))).
    pose proof (Tv_bnd u) as Hu. fold B in Hu.
    pose proof (Tv_bnd r) as Hr. fold A in Hr.
    pose proof (tdg_nA z Hz) as Ht.
    pose proof (sD_suffix [pA] (u ++ z :: r)) as Hs2. cbn [app sD dlt] in Hs, Hs2.
    pose proof (LpN_q (length (u ++ z :: r))) as HL.
    rewrite length_app in HL. cbn [length] in HL.
    replace (N.of_nat (S (length u + S (length r)))) with (N.of_nat (S (length u)) + N.of_nat (S (length r))) in HL by lia.
    rewrite N.pow_add_r in HL. fold A B in HL.
    rewrite length_app. cbn [length].
    assert (A * Tv u + 4 * A <= B * A) by nia.
    assert (tdg z * A <= 2 * A) by nia.
    lia.
Qed.
Definition notA (low : list ps) : bool := match low with [] => false | pA :: _ => false | _ => true end.
Definition critL (tl : list ps) (hm h : nat) (D7 : N) : bool :=
  (Nat.leb 1 h && Nat.leb h hm && (D7 <=? 4 ^ N.of_nat h) && notA (skipn (hm - h) tl) &&
   nfb (firstn (hm - h) tl) && okb (skipn (hm - h) tl))%bool.
Lemma critL_ok top tl hm h : NF top -> length tl = hm -> critL tl hm h (sD (top ++ tl) + 7) = true -> okW (top ++ tl).
Proof.
  intros Ht Hl H. unfold critL in H.
  apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.leb_le in H2. apply N.leb_le in H3. apply nfb_NF in H5. apply okb_ok in H6.
  pose proof (firstn_skipn (hm - h) tl) as E.
  pose proof (length_skipn (hm - h) tl) as HL.
  destruct (skipn (hm - h) tl) as [|z r] eqn:Es; [discriminate|].
  assert (Hz : z <> pA) by (intro Ez; subst z; discriminate).
  cbn [length] in HL.
  assert (EW : top ++ tl = (top ++ firstn (hm - h) tl) ++ z :: r) by (rewrite <- app_assoc, E; reflexivity).
  rewrite EW. apply okW_critF; [apply Forall_app; split; assumption|exact H6|exact Hz|].
  rewrite <- EW. replace (S (length r)) with h by lia. exact H3.
Qed.
Definition WWIN : nat := 64.
Definition okG (P : nat) (w : list ps) : bool :=
  let D7 := sD w + 7 in
  let h0 := N.to_nat (N.log2 D7 / 2 + 1) in
  let hm := (h0 + WWIN)%nat in
  if Nat.leb P hm then okb w
  else (nfb (firstn (P - hm) w) && existsb (fun h => critL (skipn (P - hm) w) hm h D7) (seq h0 WWIN))%bool.
Lemma okG_ok P w : length w = P -> okG P w = true -> okW w.
Proof.
  intros Hl. unfold okG. cbv zeta.
  set (hm := (N.to_nat (N.log2 (sD w + 7) / 2 + 1) + WWIN)%nat).
  destruct (Nat.leb_spec P hm) as [Hh|Hh]; [apply okb_ok|].
  intro H. apply andb_prop in H as [H1 H2]. apply nfb_NF in H1.
  apply existsb_exists in H2 as (h & _ & Hc).
  pose proof (firstn_skipn (P - hm) w) as E.
  assert (HL : length (skipn (P - hm) w) = hm) by (rewrite length_skipn; lia).
  rewrite <- E. apply (critL_ok _ _ hm h H1 HL). rewrite E. exact Hc.
Qed.
Definition checkG (P : nat) (rho : N) (w : list ps) : bool :=
  (Nat.eqb (length w) P && (TvF w + sD w =? 3 * rho) && okG P w)%bool.
Theorem checkG_ok P rho w : checkG P rho w = true -> blkN P rho = w.
Proof.
  unfold checkG. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.eqb_eq in H1. apply N.eqb_eq in H2. unfold TvF in H2. rewrite rv_eq, <- Tv_ofdig4 in H2.
  pose proof (okG_ok P w H1 H3) as Hok. pose proof (T_rel w) as ET.
  destruct (okW_blk w Hok) as [_ Hb]. rewrite H1 in Hb.
  replace rho with (valW w) by lia. exact Hb.
Qed.
Fixpoint iterG (fuel P : nat) (rho y : N) (w : list ps) (fz : bool) : option (list ps) :=
  match fuel with
  | O => None
  | S f =>
    let c := if fz then frz w else w in
    if checkG P rho c then Some c else iterG f P rho y (cand P (y - sD c)) fz
  end.
Lemma iterG_ok fuel P rho y : forall w fz r, iterG fuel P rho y w fz = Some r -> blkN P rho = r.
Proof.
  induction fuel as [|f IH]; intros w fz r; cbn [iterG]; [discriminate|].
  destruct (checkG P rho (if fz then frz w else w)) eqn:E; [intro H; injection H as <-; exact (checkG_ok _ _ _ E)|apply IH].
Qed.
Definition firstG (P : nat) (rho : N) : option (list ps) :=
  let y := 3 * rho in
  match iterG 5 P rho y (cand P y) false with
  | Some w => Some w
  | None => iterG 6 P rho y (cand P y) true
  end.
Lemma firstG_ok P rho w : firstG P rho = Some w -> blkN P rho = w.
Proof.
  unfold firstG. destruct (iterG 5 P rho (3 * rho) (cand P (3 * rho)) false) as [w1|] eqn:E.
  - intro H. injection H as <-. exact (iterG_ok _ _ _ _ _ _ _ E).
  - apply iterG_ok.
Qed.
