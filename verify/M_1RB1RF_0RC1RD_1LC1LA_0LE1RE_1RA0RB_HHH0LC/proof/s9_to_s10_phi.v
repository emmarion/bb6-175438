(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith Lia.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim r13_to_r13_tlaw.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s9_blk.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s8_bor.
Local Open Scope N_scope.
Lemma ofdig4_app A d : lin3e0_sim7.ofdig4 (A ++ [d]) = lin3e0_sim7.ofdig4 A + d * 4 ^ N.of_nat (length A).
Proof.
  induction A as [|a A IH]; cbn [app lin3e0_sim7.ofdig4 length]; [cbn; lia|].
  rewrite IH, Nat2N.inj_succ, N.pow_succ_r'. ring.
Qed.
Theorem Tv_ofdig4 w : Tv w = 4 * lin3e0_sim7.ofdig4 (rev (map tdg w)).
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [Tv map rev]. rewrite ofdig4_app, IH.
  rewrite length_rev, length_map, pow4_S. ring.
Qed.
Definition rv {A} (l : list A) : list A := rev_append l [].
Lemma rv_eq {A} (l : list A) : rv l = rev l.
Proof. unfold rv. rewrite rev_append_rev, app_nil_r. reflexivity. Qed.
Definition TvF (w : list ps) : N := 4 * lin3e0_sim7.ofdig4 (rv (map tdg w)).
Definition okC (P : nat) (w : list ps) : bool :=
  if nfb w then critb8 P (TvF w) (sD w)
  else match rv w with
       | pDp :: ru => let u := rv ru in (nfb u && critb8 (P - 1) (TvF u) (sD u))%bool
       | _ => false
       end.
Lemma okC_ok P w : length w = P -> okC P w = true -> okW w.
Proof.
  intros Hl. unfold okC. destruct (nfb w) eqn:En.
  - unfold TvF. rewrite rv_eq, <- Tv_ofdig4. apply critb8_ok; [apply nfb_NF; exact En | exact Hl].
  - rewrite !rv_eq. destruct (rev w) as [|b ru] eqn:Er; [discriminate|]. destruct b; try discriminate.
    intro H. rewrite !rv_eq in H. apply andb_prop in H as [H1 H2]. unfold TvF in H2. rewrite rv_eq, <- Tv_ofdig4 in H2.
    assert (Ew : w = rev ru ++ [pDp]) by (rewrite <- (rev_involutive w), Er; reflexivity).
    assert (Hlu : length (rev ru) = (P - 1)%nat) by (rewrite Ew, length_app in Hl; cbn in Hl; lia).
    pose proof (nfb_NF _ H1) as HN.
    pose proof (critb8_ok (rev ru) (P - 1) HN Hlu H2) as Hok.
    rewrite Ew. apply snoc_ok; auto.
Qed.
Definition checkW (P : nat) (rho : N) (w : list ps) : bool :=
  (Nat.eqb (length w) P && (TvF w + sD w =? 3 * rho) && okC P w)%bool.
Theorem checkW_ok P rho w : checkW P rho w = true -> blkN P rho = w.
Proof.
  unfold checkW. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.eqb_eq in H1. apply N.eqb_eq in H2. unfold TvF in H2. rewrite rv_eq, <- Tv_ofdig4 in H2.
  pose proof (okC_ok P w H1 H3) as Hok. pose proof (T_rel w) as ET.
  destruct (okW_blk w Hok) as [_ Hb]. rewrite H1 in Hb.
  replace rho with (valW w) by lia. exact Hb.
Qed.
Definition cand (P : nat) (y : N) : list ps :=
  let ds := digN (y / 4) in
  map pairOf (rv (ds ++ repeat 0 (P - length ds)%nat)).
Definition frz (w : list ps) : list ps :=
  match rv w with
  | pD :: ru => rv (pDp :: ru)
  | pB :: ru => rv (pBp :: ru)
  | _ => w
  end.
Definition cands (P : nat) (rho : N) : list (list ps) :=
  let y := 3 * rho in
  let w0 := cand P y in
  let w1 := cand P (y - sD w0) in
  let w2 := cand P (y - sD w1) in
  let w3 := cand P (y - sD (frz w2)) in
  [w2; frz w2; w3; frz w3].
Fixpoint firstOK (P : nat) (rho : N) (ws : list (list ps)) : option (list ps) :=
  match ws with
  | [] => None
  | w :: ws' => if checkW P rho w then Some w else firstOK P rho ws'
  end.
Lemma firstOK_ok P rho ws w : firstOK P rho ws = Some w -> blkN P rho = w.
Proof.
  induction ws as [|v ws IH]; cbn [firstOK]; [discriminate|].
  destruct (checkW P rho v) eqn:E; [intro H; injection H as <-; exact (checkW_ok _ _ _ E) | exact IH].
Qed.
Fixpoint findpK (fuel p P : nat) (k : N) : option nat :=
  match fuel with
  | O => None
  | S f => if Nat.leb p P then
             if N.of_nat (P - p) + k <=? LpN p then Some p else findpK f (S p) P k
           else None
  end.
Lemma findpK_spec fuel : forall p P k p', findpK fuel p P k = Some p' -> (p' <= P)%nat /\ N.of_nat (P - p') + k <= LpN p'.
Proof.
  induction fuel as [|f IH]; intros p P k p' H; cbn [findpK] in H; [discriminate|].
  destruct (Nat.leb_spec p P); [|discriminate].
  destruct (N.leb_spec (N.of_nat (P - p) + k) (LpN p)); [injection H as <-; split; assumption|].
  exact (IH _ _ _ _ H).
Qed.
Definition blkTop (P : nat) (rho : N) : option (list ps) :=
  let k := LpN P - rho in
  if ((rho <? LpN P) && (k <? 2 ^ 40))%bool then
    match findpK 64 0 P k with
    | Some p => Some (repeat pA (P - p) ++ blkN p (LpN p - (k + N.of_nat (P - p))))
    | None => None
    end
  else None.
Lemma blkTop_ok P rho w : blkTop P rho = Some w -> blkN P rho = w.
Proof.
  unfold blkTop. destruct (N.ltb_spec rho (LpN P)); [|discriminate]. cbn [andb].
  destruct (_ <? _); [|discriminate].
  destruct (findpK 64 0 P (LpN P - rho)) as [p|] eqn:Hp; [|discriminate].
  intro Hw. injection Hw as <-. destruct (findpK_spec _ _ _ _ _ Hp) as [HpP HL].
  pose proof (lin3s9_fresh.blk_top (P - p) p (LpN P - rho) ltac:(lia)) as E.
  replace (P - p + p)%nat with P in E by lia. replace (LpN P - (LpN P - rho)) with rho in E by lia.
  rewrite E. reflexivity.
Qed.
Definition blkC (P : nat) (rho : N) : list ps :=
  match blkTop P rho with
  | Some w => w
  | None =>
    match firstOK P rho (cands P rho) with
    | Some w => w
    | None => lin3e1b_fastphi2.blkW2 P rho
    end
  end.
Theorem blkC_eq P rho : blkC P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof.
  unfold blkC. rewrite lin3e1b_fastphi2.blkW2_eq, blkW_fast, lin3b1_jump.blkFast_eq.
  destruct (blkTop P rho) as [w|] eqn:ET; [symmetry; exact (blkTop_ok _ _ _ ET)|].
  destruct (firstOK P rho (cands P rho)) as [w|] eqn:E; [|reflexivity].
  symmetry. exact (firstOK_ok _ _ _ _ E).
Qed.
End lin3s9_blk.

Module lin3s22_wide.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s9_blk.
Local Open Scope N_scope.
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
End lin3s22_wide.

Module lin3s10_blk.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s8_bor.
Local Open Scope N_scope.
Lemma valW_le_app u v : valW v <= valW (u ++ v).
Proof. induction u as [|x u IH]; cbn [app valW]; lia. Qed.
Theorem blk_split u : forall v r, okW (u ++ v) -> NF u -> r <= valW v ->
  blkN (length u + length v) (valW (u ++ v) - valW v + r) = u ++ blkN (length v) r.
Proof.
  induction u as [|x u IH]; intros v r Hok Hn Hr.
  - cbn [length app Nat.add]. f_equal. lia.
  - inversion Hn as [|y w Hnx Hnu]; subst. cbn [app] in Hok. destruct Hok as [Hok _].
    pose proof (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt.
    pose proof (valW_le_app u v) as Hle.
    pose proof (IH v r Hok Hnu Hr) as E.
    cbn [length app valW]. rewrite length_app.
    set (l := LpN (length u + length v)) in *.
    set (rest := valW (u ++ v) - valW v + r) in *.
    assert (Hrest : rest < l) by (unfold rest; lia).
    replace (offp x l + valW (u ++ v) - valW v + r) with (offp x l + rest) by (unfold rest; lia).
    cbn [Nat.add blkN]. fold l.
    destruct x; cbn [nfz] in Hnx; try discriminate; cbn [offp].
    +
      destruct (N.eqb_spec (3 * l + 2 + rest) 0); [lia|].
      destruct (N.leb_spec (3 * l + 2 + rest) l); [lia|].
      destruct (N.leb_spec (3 * l + 2 + rest) (2 * l)); [lia|].
      destruct (N.eqb_spec (3 * l + 2 + rest) (2 * l + 1)); [lia|].
      destruct (N.leb_spec (3 * l + 2 + rest) (3 * l + 1)); [lia|].
      replace (3 * l + 2 + rest - 3 * l - 2) with rest by lia. rewrite E. reflexivity.
    +
      destruct (N.eqb_spec (2 * l + 2 + rest) 0); [lia|].
      destruct (N.leb_spec (2 * l + 2 + rest) l); [lia|].
      destruct (N.leb_spec (2 * l + 2 + rest) (2 * l)); [lia|].
      destruct (N.eqb_spec (2 * l + 2 + rest) (2 * l + 1)); [lia|].
      destruct (N.leb_spec (2 * l + 2 + rest) (3 * l + 1)); [|lia].
      replace (2 * l + 2 + rest - 2 * l - 2) with rest by lia. rewrite E. reflexivity.
    +
      destruct (N.eqb_spec (l + 1 + rest) 0); [lia|].
      destruct (N.leb_spec (l + 1 + rest) l); [lia|].
      destruct (N.leb_spec (l + 1 + rest) (2 * l)); [|lia].
      replace (l + 1 + rest - l - 1) with rest by lia. rewrite E. reflexivity.
    +
      destruct (N.eqb_spec (1 + rest) 0); [lia|].
      destruct (N.leb_spec (1 + rest) l); [|lia].
      replace (1 + rest - 1) with rest by lia. rewrite E. reflexivity.
Qed.
Lemma valW_repD k : valW (repeat pD k) = N.of_nat k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat valW offp]. lia. Qed.
Definition valTop (u : list ps) (k : nat) : N :=
  (lin3s9_blk.TvF (u ++ repeat pD k) + sD (u ++ repeat pD k)) / 3 - N.of_nat k.
Lemma valTop_eq u k v : length v = k -> valW (u ++ v) - valW v = valTop u k.
Proof.
  intro Hk. unfold valTop, lin3s9_blk.TvF. rewrite lin3s9_blk.rv_eq, <- lin3s9_blk.Tv_ofdig4, <- T_rel.
  rewrite N.mul_comm, N.div_mul by lia.
  pose proof (val_mid u v (repeat pD k) ltac:(rewrite repeat_length; exact Hk)) as E.
  rewrite valW_repD in E. pose proof (valW_le_app u v). lia.
Qed.
Fixpoint nfAbove (fuel k : nat) (r : N) : option (list ps) :=
  match fuel with
  | O => None
  | S f => let w := blkN k r in if nfb w then Some w else nfAbove f k (r + 1)
  end.
Definition blkMidChk (P k : nat) (rho : N) (u : list ps) : option (list ps) :=
  if (Nat.eqb (length u + k) P && nfb u)%bool then
    let b := valTop u k in
    if b <=? rho then
      let r := rho - b in
      if r <? LpN k then
        match nfAbove 64 k r with
        | Some v' =>
          if (Nat.eqb (length v') k && nfb v' && (r <=? valW v') &&
              critb8 P (lin3s9_blk.TvF (u ++ v')) (sD (u ++ v')))%bool
          then Some (u ++ blkN k r) else None
        | None => None
        end
      else None
    else None
  else None.
Theorem blkMidChk_ok P k rho u w : blkMidChk P k rho u = Some w -> blkN P rho = w.
Proof.
  unfold blkMidChk.
  destruct (Nat.eqb (length u + k) P && nfb u)%bool eqn:E1; [|discriminate].
  apply andb_prop in E1 as [E1 Hu]. apply Nat.eqb_eq in E1. apply nfb_NF in Hu.
  destruct (N.leb_spec (valTop u k) rho) as [Hb|]; [|discriminate].
  destruct (N.ltb_spec (rho - valTop u k) (LpN k)) as [Hr|]; [|discriminate].
  destruct (nfAbove 64 k (rho - valTop u k)) as [v'|]; [|discriminate].
  destruct (Nat.eqb (length v') k && nfb v' && (rho - valTop u k <=? valW v') &&
            critb8 P (lin3s9_blk.TvF (u ++ v')) (sD (u ++ v')))%bool eqn:E2; [|discriminate].
  intro H. injection H as <-.
  apply andb_prop in E2 as [E2 Hc]. apply andb_prop in E2 as [E2 Hle]. apply andb_prop in E2 as [Hk Hv].
  apply Nat.eqb_eq in Hk. apply nfb_NF in Hv. apply N.leb_le in Hle.
  assert (HN : NF (u ++ v')) by (apply NF_app; auto).
  assert (HL : length (u ++ v') = P) by (rewrite length_app; lia).
  unfold lin3s9_blk.TvF in Hc. rewrite lin3s9_blk.rv_eq, <- lin3s9_blk.Tv_ofdig4 in Hc.
  pose proof (critb8_ok _ _ HN HL Hc) as Hok.
  pose proof (blk_split u v' (rho - valTop u k) Hok Hu Hle) as E.
  rewrite (valTop_eq u k v' Hk), Hk in E.
  replace (valTop u k + (rho - valTop u k)) with rho in E by lia.
  rewrite <- E1. exact E.
Qed.
Definition uCand (P k : nat) (rho s : N) : list ps :=
  let ds := digN ((3 * rho - s) / 4 ^ N.of_nat (S k)) in
  map pairOf (lin3s9_blk.rv (ds ++ repeat 0 (P - k - length ds)%nat)).
Definition uCands (P k : nat) (rho : N) : list (list ps) :=
  let u1 := uCand P k rho 0 in
  let u2 := uCand P k rho (sD u1) in
  let u3 := uCand P k rho (sD u2) in
  let u4 := uCand P k rho (sD u3) in
  [u3; u4].
Fixpoint firstMid (P k : nat) (rho : N) (us : list (list ps)) : option (list ps) :=
  match us with
  | [] => None
  | u :: us' => match blkMidChk P k rho u with Some w => Some w | None => firstMid P k rho us' end
  end.
Lemma firstMid_ok P k rho us w : firstMid P k rho us = Some w -> blkN P rho = w.
Proof.
  induction us as [|u us IH]; cbn [firstMid]; [discriminate|].
  destruct (blkMidChk P k rho u) as [w'|] eqn:E; [intro H; injection H as <-; exact (blkMidChk_ok _ _ _ _ _ E)|exact IH].
Qed.
Definition KMID : nat := 8.
Definition blkD (P : nat) (rho : N) : list ps :=
  match lin3s9_blk.blkTop P rho with
  | Some w => w
  | None =>
    match lin3s9_blk.firstOK P rho (lin3s9_blk.cands P rho) with
    | Some w => w
    | None =>
      match firstMid P KMID rho (uCands P KMID rho) with
      | Some w => w
      | None =>
        match lin3s22_wide.firstG P rho with
        | Some w => w
        | None => lin3e1b_fastphi2.blkW2 P rho
        end
      end
    end
  end.
Theorem blkD_eq P rho : blkD P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof.
  rewrite <- lin3s9_blk.blkC_eq. unfold blkD, lin3s9_blk.blkC.
  rewrite lin3e1b_fastphi2.blkW2_eq, blkW_fast, lin3b1_jump.blkFast_eq.
  destruct (lin3s9_blk.blkTop P rho); [reflexivity|].
  destruct (lin3s9_blk.firstOK P rho (lin3s9_blk.cands P rho)); [reflexivity|].
  destruct (firstMid P KMID rho (uCands P KMID rho)) as [w|] eqn:E; [exact (eq_sym (firstMid_ok _ _ _ _ _ E))|].
  destruct (lin3s22_wide.firstG P rho) as [w|] eqn:E2; [|reflexivity].
  exact (eq_sym (lin3s22_wide.firstG_ok _ _ _ E2)).
Qed.
Definition blkE (P : nat) (rho : N) : list ps :=
  match P with
  | S p => if rho =? 0 then pDp :: blkD p (LpF p - 1) else blkD P rho
  | O => blkD P rho
  end.
Theorem blkE_eq P rho : blkE P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof.
  unfold blkE. destruct P as [|p]; [apply blkD_eq|].
  destruct (N.eqb_spec rho 0) as [->|]; [|apply blkD_eq].
  rewrite blkD_eq, !lin3e1b_fastphi2.blkW2_eq, !blkW_fast, !lin3b1_jump.blkFast_eq, lin3e0_fastphi.LpF_eq.
  reflexivity.
Qed.
End lin3s10_blk.

Module lin3s10_phi.
Import lin3t_round lin3k_phi lin3b1_jump lin3e0_fastphi.
Definition blkS (P : nat) (rho : N) : list ps :=
  if Nat.ltb 200000 P then lin3s10_blk.blkE P rho else lin3e1b_fastphi2.blkW2 P rho.
Lemma blkS_eq P rho : blkS P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof. unfold blkS. destruct (Nat.ltb 200000 P); [apply lin3s10_blk.blkE_eq|reflexivity]. Qed.
Definition phiENC (P : nat) (rho : N) : list nat := (2 :: dg (blkS P rho) ++ [0])%nat.
Definition phiONC (P : nat) (s : N) : list nat :=
  if (s =? 0)%N then (2 :: 2 :: dg (blkS P (LpF P - 1)) ++ [0])%nat
  else if (s <=? LpF P)%N then (2 :: 1 :: dg (blkS P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkS P (s - LpF P - 1)) ++ [0])%nat.
Definition phiVENC (P : nat) (rho : N) : list nat * tailT := let w := blkS P rho in (vbody [] w, vtail w).
Definition phiVO_hwNC (P : nat) (s : N) : list nat * list ps :=
  if (s =? 0)%N then ([2%nat], blkS P (LpF P - 1))
  else if (s <=? LpF P)%N then ([1%nat], blkS P (s - 1)) else ([0%nat], blkS P (s - LpF P - 1)).
Definition phiVONC (P : nat) (s : N) : list nat * tailT :=
  let h := phiVO_hwNC P s in (vbody (fst h) (snd h), vtail (snd h)).
Definition phiFNC (F : fam) (s : N) : list nat * tailT :=
  match F with
  | FE P T => (phiENC P s, T)
  | FO P T => (phiONC P s, T)
  | FVE P => phiVENC P s
  | FVO P => phiVONC P s
  end.
Lemma phiENC_eq P rho : phiENC P rho = lin3e1b_fastphi2.phiENW2 P rho.
Proof. unfold phiENC, lin3e1b_fastphi2.phiENW2. rewrite blkS_eq. reflexivity. Qed.
Lemma phiONC_eq P s : phiONC P s = lin3e1b_fastphi2.phiONW2 P s.
Proof. unfold phiONC, lin3e1b_fastphi2.phiONW2. rewrite !blkS_eq. reflexivity. Qed.
Theorem phiFNC_eq F s : phiFNC F s = lin3e1b_fastphi2.phiFNW2 F s.
Proof.
  destruct F as [P T|P T|P|P]; cbn [phiFNC lin3e1b_fastphi2.phiFNW2].
  - rewrite phiENC_eq. reflexivity.
  - rewrite phiONC_eq. reflexivity.
  - unfold phiVENC, lin3e1b_fastphi2.phiVENW2. rewrite blkS_eq. reflexivity.
  - unfold phiVONC, phiVO_hwNC, lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2. rewrite !blkS_eq. reflexivity.
Qed.
Lemma blkS_fast P rho : blkS P rho = blkFast P rho.
Proof. rewrite blkS_eq, lin3e1b_fastphi2.blkW2_eq. apply blkW_fast. Qed.
End lin3s10_phi.
