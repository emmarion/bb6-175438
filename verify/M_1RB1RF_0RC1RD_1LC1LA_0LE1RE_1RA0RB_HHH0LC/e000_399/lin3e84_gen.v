From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_lock lin3d20_eA lin3d24_leftend lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d38_level0 lin3m1_shed lin3e23_body lin3e23_end lin3e25_body lin3e25_sim lin3e57_ev lin3e57_fun lin3e65_tail lin3e65_const lin3e67_pre lin3e67_next lin3e70_next.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Lemma Fin_far (q : nat) (Fb : nat) R : Fin R -> Fin (trainR (lin3d32_climb.hc q) (Dd *> [S0]^^Fb *> R)).
Proof.
  intros [X ->]. exists (trN (hcN q) (DdR ++ (S0, N.of_nat Fb) :: X)).
  rewrite far_den, Nat2N.id. reflexivity.
Qed.
Lemma second_part (Fb : nat) R : Fin R ->
  Barr0 (retS ([2%nat; N.to_nat tA] ++ K1n) ([S0]^^(6 * Lp p') *> trainR (lin3d32_climb.hc (p' - 1)) (Dd *> [S0]^^Fb *> R))) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (N.of_nat Fb) R.
Proof.
  intro HR.
  pose proof (Fin_far (p' - 1) Fb R HR) as HX.
  destruct (PA (6 * Lp p')%nat _ HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (sA_range (S m)) as [S1 S2]. destruct (U_eA (S m)) as [U1 U2].
  destruct (regimes (S m)) as (HT & _).
  pose proof (pk_ge (S m)) as HQ.
  destruct (child_comp1 Q (eAk (S m)) sf nf (sA (S m)) gf (6 * Lp p') GsP (ls 0inf (K1n ++ KA))
              (trainR (lin3d32_climb.hc (p' - 1)) (Dd *> [S0]^^Fb *> R))
              ltac:(lia) HsL HT (eA_mod4 (S m)) ltac:(lia) U1 ltac:(lia) (C1_at_sA (S m)) Eg hP_val) as (mm & Hm & R2).
  rewrite (Vreg_lin Q nf sf HsL) in Hm.
  assert (ES : Sc Q = eAk (S m) - dk (S m)) by (unfold eAk; lia).
  assert (EF : Fc Q = eBk (S m) + 3 * eAk (S m) - 24 - dk (S m)) by (unfold eBk; lia).
  assert (Etok : (3 + mm)%nat = N.to_nat tp).
  { rewrite ES, EF in Hm. clear - Hm EN LBA Htp. lia. }
  rewrite Etok in R2.
  unfold Start. rewrite !Nat2N.id.
  replace (S p') with Q by lia.
  change (ls 0inf (([2%nat; N.to_nat tp] ++ K1n) ++ KA)) with (ls 0inf ((2%nat :: N.to_nat tp :: K1n) ++ KA)).
  rewrite (ls_two 0inf 2 (N.to_nat tp) K1n KA).
  eapply progress_trans; [exact R1 | exact R2].
Qed.
Theorem pinch_gen (t : N) (e : Z) (G : nat) X : PreI K1n Q tA t e ->
  0 <= Uout p' + e - Kturn p' -> Kd p' <= e - Kturn p' -> Fin X ->
  Barr0 (retS ([2%nat; N.to_nat t] ++ K1n) ([S0]^^G *> X)) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (Z.to_N (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X).
Proof.
  intros PT H1 H2 HX.
  pose proof (pk_ge (S m)) as HQ.
  destruct (PT G X HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  assert (HR : Fin (mk6 *> [S0]^^G *> X)) by (apply Fin_app; apply Fin_pow; exact HX).
  pose proof (child_die p' sf e gf K1n nf (mk6 *> [S0]^^G *> X) ltac:(lia)
                ltac:(replace (S p') with Q by lia; exact HsL) HK1
                ltac:(replace (S p') with Q by lia; exact Eg) H1 H2) as R2.
  replace (S p') with Q in R2 by lia.
  rewrite (hc_p p' ltac:(lia)) in R2. cbn [trainR] in R2.
  assert (E2 : (S (mS sf nf) = N.to_nat tA - 2)%nat) by (unfold mS; lia).
  rewrite E2 in R2.
  pose proof (second_part (Z.to_nat (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X) HR) as R3.
  change (retS ([2%nat; N.to_nat tA] ++ K1n) ?v) with (retS (2%nat :: N.to_nat tA :: K1n) v) in R3.
  rewrite retS_two in R3.
  replace (N.of_nat (Z.to_nat (e - Kturn p' - Kd p'))) with (Z.to_N (e - Kturn p' - Kd p')) in R3 by lia.
  eapply progress_trans; [exact R1|].
  eapply progress_trans; [exact R2 | exact R3].
Qed.
Theorem pinch_gap (a : N) (e : Z) (G : nat) X : PreI K1n Q tA (a + 2) e ->
  0 <= Uout p' + e - Kturn p' -> Kd p' <= e - Kturn p' -> Fin X ->
  Barr0 (retS K1n ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (Z.to_N (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X).
Proof.
  intros PT H1 H2 HX.
  pose proof (pinch_gen (a + 2) e G X PT H1 H2 HX) as R.
  change (retS ([2%nat; N.to_nat (a + 2)] ++ K1n) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K1n) v) in R.
  rewrite retS_two in R.
  replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in R by lia.
  exact R.
Qed.
End PinchG.
