(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3d38_level0.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e22_to_e57_ev
 e25_to_e67_next e63_to_e72_lev e68_to_e70_alg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e70_step.
Import lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e70_chk.
(* THE STOP. The register that ends a level is a fresh one that falls through a train. Its letters and the markers of the
   train are 2 p + 2 together: p + 1 and p + 1 at an odd level, p + 2 and p at an even one, where one register more has
   run and left two tokens (b = true). All that follows reads only the value, the word and the count of this register.
   The first register has p + 1 letters at both parities. At an even level its price is just too low for the whole train of
   p + 1 markers; it takes one marker, and the two tokens are the entry of this turn in the list. *)
Section Stop.
Variables (b : bool) (l : Lv).
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Definition stopM : nat := if b then S (S p) else S p.
Definition stopQ : nat := if b then p else S p.
Definition stopG : N := if b then G2E p (kOf l) gA gB else GsF p (kOf l) gA gB.
(* When the stop overflows, it leaves a row of stopA - 2 blanks. *)
Definition stopA : Z := lin3e55_off.aF stopM stopQ stopG.
Definition reTokE : N := Z.to_N (3 + mRE p (kOf l) gA gB).
Definition stepTail : list N := if b then 2%N :: reTokE :: tailO l else tailO l.
Lemma stop_width : (stopM + stopQ = 2 * p + 2)%nat.
Proof. unfold stopM, stopQ. destruct b; lia. Qed.
End Stop.
(* What a row of stopA - 2 blanks leaves of the value of the register at the stop, behind the gap. *)
Definition landY (m : nat) : Z := 80 * aL m + 28.
Definition stepTime (b : bool) (m : nat) (l : Lv) : Z := lin3e67_pre.price15 (lp l) (stopA b l) (landY m) / 15 + 6.
Notation levelTail m l := (stepTail (Nat.even m) l).
Notation levelTime m l := (stepTime (Nat.even m) m l).
End lin3e70_step.

Module lin3e70_real.
Import lin3e65_child lin3e69_size.
Local Opaque Z.of_nat N.of_nat Z.to_N Z.of_N.
Theorem price15_div p a Y : exists w, lin3e67_pre.price15 p a Y = 15 * w.
Proof.
  unfold lin3e67_pre.price15, UcR. set (P := Z.of_nat (2 * p + 4)). replace (2 * p + 4)%nat with (2 * (p + 2))%nat by lia. rewrite FF_16.
  destruct (pow16_15 (p + 2 + 1)) as [q E]. rewrite E.
  exists (22 * (15 * q * q + 2 * q) - 8 * (P + 3) * (15 * q + 1 + 1) - 2 * (15 * q + 1) * (Y - 8 * Z.of_nat p - 30) + a - Y + 10 * q + 16 * Z.of_nat p + 53).
  clearbody P. ring.
Qed.
Local Transparent Z.of_nat N.of_nat Z.to_N Z.of_N.
End lin3e70_real.

Module lin3e84_gen.
Import lin3r_rules lin3k_phi lin3c3_marker lin3d16_seeds lin3d20_eA lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d38_level0 lin3m1_shed
 lin3e23_body lin3e23_end lin3e25_body lin3e57_ev lin3e65_tail lin3e65_const lin3e67_pre lin3e67_next.
Section PinchG.
Variables (m : nat) (K1n : list nat) (tp tA : N).
Local Notation Q := (pk (S m)).
Local Notation p' := (pk (S m) - 1)%nat.
Local Notation gAn' := (lin3e67_next.gAn' m).
Hypothesis HK1 : Forall (le 2%nat) K1n.
Hypothesis Htp : (3 <= tp)%N.
Hypothesis HtA : (3 <= tA)%N.
Hypothesis PA : PreI K1n Q tA tA (eAk (S m)).
Hypothesis LBA : Z.of_N tp - Z.of_N tA = eBk (S m) - eAk (S m).
Hypothesis HzA : 0 <= Uout (pk (S m)) + zAk m.
Hypothesis HGs : Z.of_nat (tokB1 m - 2) <= Z.of_nat gAn' + Z.of_nat (6 * Lp p').
Definition GsP : nat := (gAn' + 6 * Lp p' - (tokB1 m - 2))%nat.
Lemma hP_val : Z.of_nat (6 * Lp p') = Hblank Q (eAk (S m)) 1 GsP.
Proof.
  pose proof (hA_valg m tp tA Htp HtA HzA) as E. unfold Hblank in *. unfold GsP. lia.
Qed.
Lemma second_part (Fb : nat) R : Fin R ->
  Barr0 (retS ([2%nat; N.to_nat tA] ++ K1n) (openTrain Long p' Fb R)) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (N.of_nat Fb) R.
Proof.
  intro HR. unfold Start. rewrite !Nat2N.id. replace (S p') with Q by (pose proof (pk_ge (S m)); lia).
  assert (HH : (32 * Q + 30 <= 6 * Lp p')%nat) by (pose proof (pk_ge (S m)) as G; pose proof (one_marker.Lp_wide p' ltac:(lia)) as L; clear - G L; lia).
  exact (run_short m K1n tp tA Htp HtA PA LBA _ _ _ (Fin_train _ p' Fb R HR) HH hP_val).
Qed.
(* The turn and the death take Kturn + Kd from the offset. The g blanks above that lie behind the new register. *)
Theorem pinch_gap (a : N) (g G : nat) X : PreI K1n Q tA (a + 2) (Kturn p' + Kd p' + Z.of_nat g) ->
  Fin X ->
  Barr0 (retS K1n ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (N.of_nat g) (mk6 *> [S0]^^G *> X).
Proof.
  intros PT HX. pose proof (lin3d27_death.Kd_nonneg p') as K0.
  assert (U0 : 0 <= Uout p') by (apply lin3d25_comp.Uout_nonneg).
  pose proof (pk_ge (S m)) as HQ.
  destruct (PT G X HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  change (retS ([2%nat; N.to_nat (a + 2)] ++ K1n) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K1n) v) in R1.
  rewrite retS_two in R1. replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in R1 by lia.
  assert (HR : Fin (mk6 *> [S0]^^G *> X)) by (apply Fin_app; apply Fin_pow; exact HX).
  pose proof (child_die p' sf _ gf K1n nf (mk6 *> [S0]^^G *> X) ltac:(lia)
                ltac:(replace (S p') with Q by lia; exact HsL) HK1
                ltac:(replace (S p') with Q by lia; exact Eg) ltac:(lia) ltac:(lia)) as R2.
  rewrite train_S in R2.
  replace (S p') with Q in R2 by lia. replace (Z.to_nat _) with g in R2 by lia.
  assert (E2 : (S (mS sf nf) = N.to_nat tA - 2)%nat) by (unfold mS; lia).
  rewrite E2 in R2.
  pose proof (second_part g (mk6 *> [S0]^^G *> X) HR) as R3.
  change (retS ([2%nat; N.to_nat tA] ++ K1n) ?v) with (retS (2%nat :: N.to_nat tA :: K1n) v) in R3.
  rewrite retS_two in R3.
  eapply progress_trans; [exact R1|].
  eapply progress_trans; [exact R2 | exact R3].
Qed.
End PinchG.
End lin3e84_gen.
