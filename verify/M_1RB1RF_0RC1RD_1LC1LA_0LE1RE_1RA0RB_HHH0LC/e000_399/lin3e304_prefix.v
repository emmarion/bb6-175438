From L3 Require lin3e27_geo lin3e302_positive lin3e302_rise lin3e304_drift lin3e304_scan lin3e40_w4.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e302_rise lin3e302_positive lin3e27_geo lin3e40_w4 lin3e304_drift lin3e304_scan.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma drift_shrink l C V N t u :
 2<=l -> 0<=V -> (t<=u)%nat -> drift l C V N u -> drift l C V N t.
Proof.
 intros L H K B. unfold drift in *.
 eapply Z.le_lt_trans;[|exact B]. apply Z.mul_le_mono_nonneg_r;[exact H|].
 apply Z.mul_le_mono_nonneg_l.
 - apply Z.pow_nonneg;unfold muL;lia.
 - apply Z.pow_le_mono_r;[pose proof (lamNext_ge l L)|];lia.
Qed.
Local Opaque lamNext lin3e302_pure.factor.
Lemma weight_nonneg P l n V :
 2<=l -> 0<=V -> 0<=upward P l n V.
Proof.
 intros L H. unfold upward. apply Z.div_pos.
 - apply Z.mul_nonneg_nonneg;[|assumption].
   apply Z.mul_nonneg_nonneg;[pose proof (factor_pos P l L);lia|apply Z.pow_nonneg;unfold muL;lia].
 - apply Z.mul_pos_pos;[pose proof (lamNext_ge l L);lia|apply Z.pow_pos_nonneg;lia].
Qed.
Local Opaque lin3e39_inst.lamT upward lin3e304_many.threshold.
Theorem scan_prefix ka A b i n V J K :
 0<=V -> (J<=K)%nat -> scan ka A b K i n V -> scan ka A b J i n V.
Proof.
 revert i V. induction n as [|n IH];intros i V H L;cbn [scan].
 - apply drift_shrink;[apply lamT_ge|exact H|apply Nat.mul_le_mono_r;exact L].
 - intros [T U]. split.
   + eapply drift_shrink;[apply lamT_ge|exact H|apply Nat.mul_le_mono_r;exact L|exact T].
   + apply IH;[apply weight_nonneg;[apply lamT_ge|exact H]|exact L|exact U].
Qed.
Lemma drift_finite l C V N t :
 2<=l -> 0<V -> drift l C V N t -> Z.of_nat t<l^Z.of_nat (S N)*C.
Proof.
 intros L H D. unfold drift in D.
 pose proof (Z.pow_gt_lin_r (lamNext l) (Z.of_nat t) ltac:(pose proof (lamNext_ge l L);lia) ltac:(lia)) as K.
 assert (P:0<muL l^Z.of_nat N) by (apply Z.pow_pos_nonneg;unfold muL;lia).
 eapply Z.lt_le_trans;[exact K|]. eapply Z.le_trans;[|apply Z.lt_le_incl;exact D].
 set (x:=lamNext l^Z.of_nat t) in *. set (y:=muL l^Z.of_nat N) in *.
 assert (x<=y*x) by nia. nia.
Qed.
