(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c3_to_d16_seeds d18_to_d26_hand e15_to_e17_bval e17_to_e54_endl e50_to_e54_e3end e51_to_z07_low e54_to_e90_res e9_to_e16_pi
 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e98_frz0.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_word lin3e51_blife lin3e51_wake
 lin3e51_wakef lin3zg_touch.
Definition Nfz (p : nat) : nat := 8 * Lp p + 4 * p + 12 - rl (Tp :: T1 :: fzr p).
Lemma frz_room0 p : Nfz p + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Proof.
  unfold Nfz. pose proof (clO_le p (2 * Lp p - 1)) as HC. unfold clO in HC. rewrite <- fzr_eq in HC.
  pose proof (lin3d18_late.Lp_ge p) as HL. lia.
Qed.
Definition mf0 := mE 0.
End lin3e98_frz0.

Module lin3e98_wake.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_val lin3e17_any lin3e48_abse lin3e82_word
 lin3zg_touch lin3e51_wakef lin3e98_frz0 lin3e98_train.
Local Open Scope Z_scope.
Definition Iwk (h q p : nat) (E : Z) : Z := 8 * (1 + Z.of_nat h) * 4 ^ Z.of_nat q - 2 * 4 ^ Z.of_nat (S p) - 2 - 2 * E.
Definition wakeV (h q p : nat) (E : Z) : Z := 16 * absI (Iwk h q p E) (dtsN p) + 16.
Lemma six_Lp p : 6 * Z.of_nat (Lp p) = 2 * 4 ^ Z.of_nat (S p) - 2.
Proof. pose proof (lin3r13_tlaw.LpN_Z p) as H. rewrite LpN_eq, nat_N_Z in H. lia. Qed.
Definition wake_run h w G p q V :=
  exists Z k, length Z = q /\ Ew Z = V /\
    forall l n rr, cfgR l n (regP [h] w) ([S0]^^G *> fzB p ([S0]^^(Nfz p) *> rr)) -[tm]->+
                   cfgR l (3 * k + n) (regP [] Z) (tc t1 *> rr).
Theorem wake_law h w G p : (h <= 1)%nat -> w <> [] -> (1 <= p)%nat -> (G mod 4 = 0)%N ->
  let q := length w in let E := Ew w - Z.of_N G in
  0 <= E ->
  2 * E + 4 * (Z.of_nat (mf0 q) + 1) + 12 * Z.of_nat q + 16 <= 8 * 4 ^ Z.of_nat q * (Z.of_nat h + 1) ->
  (4 * (mf0 q + 1) + 12 * q + 12 <= 6 * Lp p)%nat ->
  4 ^ Z.of_nat p <= Iwk h q p E ->
  wake_run h w (N.to_nat G) p (q + p + 3) (wakeV h q p E).
Proof.
  intros Hh Hne Hp HG q E HE HS HR HI.
  assert (HU : Forall (fun x => (x <= 1)%nat) [h]) by (constructor; [exact Hh|constructor]).
  destruct (jumpS [h] HU tE (or_introl eq_refl) w G Hne ltac:(rewrite HG; fold E; lia)) as (X & j0 & LX & EX & _ & _ & _ & R0).
  rewrite HG in EX, R0. replace (Ew w - Z.of_N G + Z.of_N 0) with E in EX by (unfold E; lia).
  pose proof (frozen_wakes p (Nfz p) 0 Hp (frz_room0 p)) as W.
  destruct (touch0_hd _ _ _ (touch_wakes 0 _ _ _ _ ltac:(lia) W)
    h X Hh ltac:(lia) ltac:(rewrite LX, EX; exact HS) ltac:(rewrite LX; exact HR))
    as (Z1 & k1 & c1 & _ & _ & A3 & A4 & A5 & R1).
  rewrite LX in A3, A4, A5. fold q in A3, A4, A5.
  unfold Eh, hv in A4. rewrite A3, LX in A4. fold q in A4. rewrite !p4S in A4.
  pose proof (six_Lp p) as E6.
  set (G1 := N.of_nat (6 * Lp p - c1)).
  assert (EI : Ew Z1 - Z.of_N G1 = Iwk h q p E).
  { unfold G1, Iwk. fold mf0 in A5. clear - HR A4 A5 E6 EX. lia. }
  assert (HG1 : (G1 mod 4 <= 2)%N).
  { destruct (lin3e82_step.Ew_4 Z1) as [m EM].
    apply N2Z.inj_le. rewrite N2Z.inj_mod. unfold Iwk in EI.
    change (Z.of_N 4) with 4. change (Z.of_N 2) with 2. clear - EI EM. lia. }
  destruct (db_train [] Z1 G1 p eq_refl ltac:(intro E0; rewrite E0 in A3; discriminate) HG1 ltac:(rewrite EI; exact HI))
    as (Z & k & L & EZ & _ & R2).
  exists Z, (k + k1 + j0)%nat. split; [lia|]. split; [rewrite EZ, EI; reflexivity|].
  intros l n rr. eapply evstep_progress_trans; [exact (R0 l n _)|].
  rewrite Nat.add_0_r in R1. eapply progress_evstep_trans; [exact (R1 l _ rr)|].
  unfold G1 in R2. rewrite Nat2N.id in R2.
  replace (3 * (k + k1 + j0) + n)%nat with (3 * k + (3 * k1 + (3 * j0 + n)))%nat by (clear;lia). exact (R2 l _ rr).
Qed.
End lin3e98_wake.
