From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e302_rise lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e20_zone lin3e305_room lin3e305_rate lin3e305_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma quartic_size P :
 4^Z.of_nat (Pnx P)=2^16*(4^Z.of_nat P)^4.
Proof.
 change (2^16) with (4^8). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia.
 f_equal. unfold Pnx. lia.
Qed.
Lemma scale_pos ka i : 0<row_scale ka i.
Proof. unfold row_scale. apply Z.mul_pos_pos;[pose proof (lamT_ge i);lia|apply Z.pow_pos_nonneg;lia]. Qed.
Local Opaque upward lamNext depth_unit.
Theorem transfer_size ka i n V :
 (0<n)%nat -> 0<=V ->
 upward (PL ka (S i)) (lamT i) n V * row_scale ka i <=
   2^(129*depth_unit i+2*Z.of_nat n)*V * row_scale ka (S i).
Proof.
 intros H B. set (P:=PL ka (S i)). set (l:=lamT i).
 change (upward P l n V*(l*4^Z.of_nat P)<=
   2^(129*depth_unit i+2*Z.of_nat n)*V * (lamNext l*4^Z.of_nat (Pnx P))).
 pose proof (lamT_ge i) as D. fold l in D.
 pose proof (depth_pos i) as I.
 rewrite quartic_size,Z.pow_add_r by lia.
 set (x:=4^Z.of_nat P).
 assert (X:0<=x) by (unfold x;apply Z.pow_nonneg;lia).
 rewrite Z.mul_assoc.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[exact X|exact (weight_bound P l n V D H B)]|].
 eapply Z.le_trans with ((2^14*l^3*2^(2*Z.of_nat n))*V*(lamNext l*(2^16*x^4))).
 - apply Z.eq_le_incl. fold x. ring.
 - apply Z.mul_le_mono_nonneg_r.
   + apply Z.mul_nonneg_nonneg;[pose proof (lamNext_ge _ D);lia|].
     apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
   + apply Z.mul_le_mono_nonneg_r;[exact B|]. apply Z.mul_le_mono_nonneg_r;
       [apply Z.pow_nonneg;lia|exact (transfer_rate i)].
Qed.
Local Opaque row_scale.
Lemma transfer_step ka i n V E F :
 (0<n)%nat -> 0<=V -> 0<=F -> F+129*depth_unit i+2*Z.of_nat n<=E ->
 2^E*V<=row_scale ka i ->
 2^F*upward (PL ka (S i)) (lamT i) n V<=row_scale ka (S i).
Proof.
 intros N B Z L W. pose proof (depth_pos i) as D.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos ka i))).
 rewrite <-Z.mul_assoc.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact (transfer_size ka i n V N B)]|].
 rewrite !Z.mul_assoc,<-Z.pow_add_r by lia.
 rewrite (Z.mul_comm (row_scale ka (S i))).
 apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos ka (S i));lia|].
 eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact B|apply Z.pow_le_mono_r;lia].
Qed.
