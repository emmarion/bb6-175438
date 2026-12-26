From L3 Require lin3e257_exit lin3e27_geo lin3e302_rise lin3e305_rate lin3e305_room lin3e305_transfer lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e566_weight.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e302_rise lin3e257_exit lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e305_room lin3e305_transfer lin3e305_rate lin3e566_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale.
Lemma child_upward P l V : 2<=l ->
 upward P l 2 (lamNext l*l^5*V)=childWeight P l V.
Proof.
 intro L. unfold upward,childWeight.
 change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2.
 apply exact_quotient.
 - pose proof (lamNext_ge l L). nia.
 - ring.
Qed.
Lemma tower_coefficient i :
 lamNext (lamT i)*lamT i^5<=2^(342*depth_unit i).
Proof.
 pose proof (multiplier_size i) as A. pose proof (multiplier_size (S i)) as B.
 rewrite depth_step in B. change (4*lamNext (lamT i)<=2^(38*(4*depth_unit i))) in B.
 pose proof (lamT_ge i) as C. pose proof (lamNext_ge _ C).
 replace (342*depth_unit i) with (38*(4*depth_unit i)+38*depth_unit i*5) by ring.
 pose proof (depth_pos i).
 rewrite Z.pow_add_r,(Z.pow_mul_r 2 (38*depth_unit i) 5) by lia.
 apply Z.mul_le_mono_nonneg;try lia;try (apply Z.pow_nonneg;lia);apply Z.pow_le_mono_l;lia.
Qed.
Lemma child_scale k i E V :
 0<=V -> 0<=E ->
 2^(E+471*depth_unit i+4)*V<=row_scale k i ->
 2^E*childWeight (PL k (S i)) (lamT i) V<=row_scale k (S i).
Proof.
 intros B F D. pose proof (lamT_ge i) as L. pose proof (lamNext_ge _ L).
 rewrite <-child_upward by exact L. pose proof (depth_pos i).
 refine (transfer_step k i 2 _ (E+129*depth_unit i+4) E ltac:(lia) _ F ltac:(lia) _).
 - apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact B].
 - rewrite Z.mul_assoc. eapply Z.le_trans;[|exact D].
   apply Z.mul_le_mono_nonneg_r;[exact B|].
   replace (E+471*depth_unit i+4) with ((E+129*depth_unit i+4)+342*depth_unit i) by ring.
   rewrite (Z.pow_add_r 2 (E+129*depth_unit i+4) (342*depth_unit i)) by lia. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact (tower_coefficient i)].
Qed.
