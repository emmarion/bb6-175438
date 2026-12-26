From L3 Require lin3e0_sim7 lin3e1b_fastphi2 lin3s9_fresh.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s8_bor.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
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
