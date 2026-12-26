From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d14_kappa.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s3_fdesc lin3r6_desc lin3d26_debris.
From Coq Require Import List Arith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma c_contact7 : forall l r, l {{B}}> [0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_death1 : forall l r,
  l <* <[1;1;0;0] {{C}}> [1;0; 0;0;1;1;1; 1;1;1; 1;1;1; 1;1;1; 1;1;1] *> [0]^^36 *> r -[tm]->*
  l <* [1]^^32 <* <[0;1;1;0] <* [1]^^8 <* <[0;1;1;0;1;1;1;0] {{C}}> [1;0;0;1;1;1;1] *> r.
Proof. intros l r. cbn [lpow]. es' & l r. Qed.
Lemma contact7 l K Y r :
  CBr l K [] ([S0] *> [S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (3%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_contact7 (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
Local Open Scope nat_scope.
Fixpoint dstk (q : nat) : list nat := match q with O => [3; 2; 8] | S q' => dstk q' ++ [2; gtok (S q')] end.
Lemma death1 l0 r : cfgR l0 2 (enc (phiO 1 8)) (tc tE *> [S0]^^36 *> r) -[tm]->* CHr l0 (dstk 1) [T1] ([S1] *> r).
Proof. exact (c_death1 l0 r). Qed.
Definition clO (q s : nat) : nat := rl (enc (phiO q s)).
Lemma dsum_dg_le w : dsum (dg w) <= 3 * length w.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [dg length]. rewrite lin3d14_kappa.dsum_app. destruct x; cbn [pdig dsum]; lia. Qed.
Lemma clO_le q s : clO q s <= 9 * q + 13.
Proof.
  unfold clO, phiO. pose proof (dsum_dg_le (blk q (Lp q - 1))) as A. pose proof (dsum_dg_le (blk q (s - 1))) as B0.
  pose proof (dsum_dg_le (blk q (s - Lp q - 1))) as C. rewrite !blk_len in *.
  destruct (s =? 0); [|destruct (s <=? Lp q)]; rewrite rl_enc; cbn [dsum length];
    rewrite ?lin3d14_kappa.dsum_app, ?length_app, ?lin3d14_kappa.dg_len', ?blk_len; cbn [dsum length]; lia.
Qed.
Lemma Lp_ge q : q + 1 <= Lp q.
Proof. induction q as [|q IH]; cbn [Lp]; lia. Qed.
Lemma level_cost q c : 2 <= q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) tE = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), tE, c) ->
  usedF (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) + usedEnd (FO q tE) + c + clO q (2 * Lp q - 2) =
  6 * Lp q + 6 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros Hq HR. pose proof (Lp_pos q) as HL.
  assert (HF : famOK (FO q tE)) by (left; reflexivity).
  pose proof (usedF_eq (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd tlen tc length] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q tE)) as C2. cbn [tlen tc length] in C2.
  assert (UE : usedEnd (FO q tE) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd tlen tc length]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1. cbn [tlen tc length] in C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Theorem Bdesc q : 1 <= q -> forall l0 D g r, D + clO q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 9 ->
  cfgR l0 2 (enc (phiO q (2 * Lp q - 2))) (tc tE *> [S0]^^(D + g) *> r) -[tm]->* CHr l0 (dstk q) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  induction q as [|q IH]; intros Hq l0 D g r HD; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0].
  - assert (D = 36) by (cbn in HD; lia). subst D.
    rewrite zeros_add. exact (death1 l0 ([S0]^^g *> r)).
  - assert (Hq1 : 1 <= q) by lia. pose proof (Lp_pos q) as HL. pose proof (Lp_ge q) as HG.
    destruct (conjO q (2 * Lp q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
    replace (2 * Lp q - 1 - 1) with (2 * Lp q - 2) in Hc by lia.
    pose proof (level_cost (S q) c ltac:(lia)) as LC. replace (S q - 1) with q in LC by lia. specialize (LC Hc).
    pose proof (clO_le q (2 * Lp q - 2)) as BD.
    set (b := usedF (FO (S q) tE) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) + usedEnd (FO (S q) tE) + c) in *.
    set (D' := 8 * Lp q + 4 * q + 9 - clO q (2 * Lp q - 2)).
    assert (ED : D = b + D') by (unfold D'; cbn [Lp] in *; lia).
    destruct (fstep (S q) tE (2 * Lp (S q) - 2) 2 (D + g) l0 r _ _ c (or_introl eq_refl) ltac:(lia) ltac:(lia)
                ltac:(replace (S q - 1) with q by lia; exact Hc) ltac:(fold b; lia)) as (_ & _ & R1).
    fold b in R1. replace (S q - 1) with q in R1 by lia.
    eapply evstep_trans; [exact R1|].
    replace (D + g - b) with (D' + g) by lia.
    pose proof (IH Hq1 (ls l0 [2; 6 + 3 * (2 * Lp (S q) - 2) + 2]) D' g r ltac:(unfold D'; lia)) as R2.
    eapply evstep_trans; [exact R2|].
    cbn [dstk]. unfold CHr. rewrite ls_app'.
    replace (6 + 3 * (2 * Lp (S q) - 2) + 2) with (gtok (S q)) by (unfold gtok; pose proof (Lp_pos (S q)); lia).
    apply evstep_refl.
Qed.
Theorem Blife p Y : 1 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) ->
  forall l K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr l K [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr l (dstk p ++ 3 :: K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l K N g r HN. pose proof (Lp_pos p) as HL.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HG. unfold clO in BD.
  set (D := N - c).
  assert (EN : N = c + D) by (unfold D; lia).
  eapply evstep_trans; [apply contact7|].
  rewrite EN, <- Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls l (3 :: K)) 2) Y tE _ tE c ([S0]^^(D + g) *> r) Hc)|].
  eapply evstep_trans; [exact (Bdesc p Hp (ls l (3 :: K)) D g r ltac:(unfold clO, D; lia))|].
  unfold CHr. rewrite ls_app'. apply evstep_refl.
Qed.
