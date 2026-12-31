(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d20_to_d32_climb.
From L3 Require Import c3_to_d16_seeds d18_to_d26_hand d25_to_s5_absorb d27_to_s14_ffast e22_to_e57_ev.
From L3 Require lin3e55_chk lin3e16_lives lin3e55_off.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e70_chk.
Import lin3k_phi lin3d25_comp lin3d26_debris lin3m3_reent lin3m3_beven lin3e23_body lin3e23_seq lin3e25_body lin3d18_frame lin3e55_even lin3e55_chk
 lin3d25_train.
Section Chk.
Variables (p : nat) (k : nat) (gA0 gB0 NA : Z).
Local Open Scope Z_scope.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Local Notation M2 := (S (S p)).
Definition eE : Z := Z.of_N (GsF p k gA0 gB0) - Uout (S p).
Definition mRE : Z := mRzF p eE.
Definition GBE : N := GBF p k gA0 gB0 eE.
Definition e2E : Z := Z.of_N GBE - Uout p - lin3d25_train.Kturn (p - 1).
Definition st3E (h : N) : Z := lin3s2_train.stepZ (Uout (p - 1)) (lin3d25_comp.cA (p - 1)) (lin3s2_train.pw2 (p - 1)) e2E h.
Definition hME : N := Z.to_N (hMzF p e2E).
Definition st2E : Z :=
  lin3s2_train.stepZ (Uout M2) (lin3d25_comp.cA M2) (lin3s2_train.pw2 M2) (lin3d28_climb.cstep (S p) eE (6 * Lp p)%nat) hME.
Definition G2E : N := G1F p st2E.
Definition KdmE : Z := lin3d27_death.Kd (p - 1).
Definition FbT (h : N) : N := Z.to_N (st3E h - KdmE).
(* The counter stop and the two table columns use the same affine
   walks and the same reentry, at the gap determined by this level. *)
Definition evC : Prop :=
  (3 <= p)%nat /\ (2 <= k)%nat /\ 0 <= gA0 /\ 0 <= gB0 /\
  affineTo p gA0 gB0 k /\ 0 <= mRE /\
  0 <= eBpF p k gA0 gB0 eE + UoutC p /\ 0 <= mmemZ (p - 1) e2E /\
  NA <= WB p - cAC p - 3 * zB p gA0 gB0 0 /\
  Reent (S p) (GsF p k gA0 gB0) (6 * lin3b1_jump.LpN p) hME eE st2E.
Definition K1Z : list nat := [2%nat; (3 + Z.to_nat mRE)%nat] ++ dstk (map (mA p gAn gBn) (seq 0 k)).
Lemma KdmE_eq : KdmE = lin3d27_death.Kd (p - 1).
Proof. reflexivity. Qed.
Lemma FbT_eq h : FbT h = Fb2F p (st3E h).
Proof. unfold FbT, Fb2F. rewrite KdmE_eq. reflexivity. Qed.
Variables (KAc KBc : list nat).
Hypothesis HKA : Forall (le 2%nat) KAc.
Hypothesis HKB : Forall (le 2%nat) KBc.
Hypothesis MA : MemoAf p KAc KBc gAn (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc gAn gBn.
Theorem turn_col h : evC -> Beven p GBE h e2E (st3E h) ->
  Turn M2 (dts p) (K1Z ++ KAc) G2E (N.to_nat h) (FbT h).
Proof.
  intros (Hp3 & Hk2 & HgA & HgB & HL & HmR0 & HeBp & Hmm0 & HNA & R2) BE.
  destruct (affine_facts p k gA0 gB0 NA eE Hp3 Hk2 HgA HgB HL HNA HmR0 HeBp) as
    (HAm & HGs & HB & HGB & HNA').
  assert (EhM : hME = N.of_nat (S (lin3s2_train.mmem (p - 1) e2E))).
  { unfold hME, hMzF. rewrite <- (mmemZ_eq (p - 1) e2E) by lia. clear - Hmm0;lia. }
  rewrite EhM in R2.
  rewrite HGs in R2. pose proof (turn_even p Hp3 KAc KBc gAn gBn (Z.to_nat NA) HKB MA MB k ltac:(lia) GBE eE e2E st2E) as T.
  specialize (T HAm HB HGB HNA' R2).
  rewrite FbT_eq. unfold G2E, G1F, Fb2F. apply T. rewrite N2Nat.id. exact BE.
Qed.
End Chk.
End lin3e70_chk.
