From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d25_train lin3s3_fdesc lin3d26_debris lin3c2_coll lin3e50_btrain lin3e51_blife lin3e51_wake.
From Coq Require Import List Arith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma c_wake1 : forall l r, l {{B}}> [1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Lemma wake1_r l K Y r : CBr l (2%nat :: K) [] ([S1] *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l K) 2%nat) [3%nat] Y r.
Proof. unfold CBr, base. cbn [rs rc ls lpow Str_app app]. exact (c_wake1 (ls l K <* [S1;S1] <* [S0]) (rs Y r)). Qed.
Local Open Scope nat_scope.
Lemma level_cost_s q s c : 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) tE = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), tE, c) ->
  usedF (FO q tE) s s + usedEnd (FO q tE) + c + clO q s = 3 * s + 12 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros Hq Hs HR.
  assert (HF : famOK (FO q tE)) by (left; reflexivity).
  pose proof (usedF_eq (FO q tE) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd tlen tc length] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q tE)) as C2. cbn [tlen tc length] in C2.
  assert (UE : usedEnd (FO q tE) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd tlen tc length]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1. cbn [tlen tc length] in C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Definition dstk2 (p : nat) : list nat := dstk (p - 1) ++ [2; 6 * Lp p - 1].
Theorem Blife2 p Y : 2 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 2)) ->
  forall l K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 9 ->
  CBr l (2 :: K) [] ([S1] *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr l (dstk2 p ++ K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l K N g r HN. pose proof (Lp_ge5 p ltac:(lia)) as HL. pose proof (Lp_ge5 (p - 1) ltac:(lia)) as HL1.
  assert (ELp : Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  destruct (conjO p (2 * Lp p - 2) tE (or_introl eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp p - 2 - 1) with (2 * Lp p - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  destruct (conjO (p - 1) (2 * Lp (p - 1) - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp (p - 1) - 1 - 1) with (2 * Lp (p - 1) - 2) in Hc1 by lia.
  pose proof (level_cost_s p (2 * Lp p - 3) c1 Hp ltac:(lia) Hc1) as LC.
  pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. pose proof (Lp_ge (p - 1)) as HG.
  set (b := usedF (FO p tE) (2 * Lp p - 3) (2 * Lp p - 3) + usedEnd (FO p tE) + c1) in *.
  set (D' := 8 * Lp (p - 1) + 4 * (p - 1) + 9 - clO (p - 1) (2 * Lp (p - 1) - 2)).
  unfold clO in LC, BD.
  assert (EN : N = c0 + (b + D')) by (unfold D', clO; lia).
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, <- !Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls l K) 2) Y tE _ tE c0 ([S0]^^(b + (D' + g)) *> r) Hc0)|].
  destruct (fstep p tE (2 * Lp p - 3) 2 (b + (D' + g)) (ls l K) r _ _ c1 (or_introl eq_refl) Hp ltac:(lia) Hc1 ltac:(fold b; lia))
    as (_ & _ & R1).
  fold b in R1.
  eapply evstep_trans; [exact R1|].
  replace (b + (D' + g) - b) with (D' + g) by lia.
  eapply evstep_trans; [exact (Bdesc (p - 1) ltac:(lia) (ls (ls l K) [2; 6 + 3 * (2 * Lp p - 3) + 2]) D' g r ltac:(unfold D'; lia))|].
  unfold CHr, dstk2. rewrite !ls_app'.
  replace (6 + 3 * (2 * Lp p - 3) + 2) with (6 * Lp p - 1) by lia. apply evstep_refl.
Qed.
Section WKV.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 2)).
Variables (N g : nat).
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 9.
Lemma life_walk2 D l m r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp p - 3) *> trainR (dts p) (Db *> [S0]^^g *> r)).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  eapply evstep_trans; [exact (Blife2 p Y Hp EY (base l m) (stk D) N g r HN)|].
  pose proof (Lp_ge5 p ltac:(lia)) as HL.
  assert (ELp : Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  assert (HW : walk (dstk2 p ++ stk D) [T1] = Some (enc (inc_head D) ++ repeat Tp (6 * Lp p - 4) ++ T1 :: T0 :: wtl (p - 1))).
  { unfold dstk2. rewrite <- app_assoc, walk_app, walk_dstk.
    replace (6 * Lp p - 1) with (S (S (S (6 * Lp p - 4)))) by lia.
    cbn [app walk nz andb Nat.leb]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc]. rewrite rs_wtl.
  assert (ET : forall X : side, [S0]^^(6 * Lp p - 4) *> [S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp (p - 1)) *> trainR (dts (p - 1)) X =
                               [S0]^^(6 * Lp p - 3) *> trainR (dts p) X).
  { intro X. destruct p as [|p']; [lia|]. replace (S p' - 1) with p' in * by lia. cbn [dts trainR].
    change ([S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp p') *> trainR (dts p') X)
      with (S0 >> mk6 *> [S0]^^(6 * Lp p') *> trainR (dts p') X).
    rewrite zeros_S. replace (S (6 * Lp (S p') - 4)) with (6 * Lp (S p') - 3) by lia. reflexivity. }
  rewrite ET. apply evstep_refl.
Qed.
End WKV.
