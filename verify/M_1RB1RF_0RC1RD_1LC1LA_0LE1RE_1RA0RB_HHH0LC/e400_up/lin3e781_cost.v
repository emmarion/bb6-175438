From Coq Require Import Arith Lia ZArith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e304_many lin3e305_room lin3e305_transfer lin3e566_weight lin3e641_seed lin3e641_cost.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque row_scale childWeight lamT.
Lemma prepaid_cost l :
 2<=l -> 16*(2^14*lamNext l^2)<=2^34*l^9.
Proof.
 intro L.
 assert (H:lamNext l<=(2*l)^4).
 { unfold lamNext. replace ((2*l)^4) with ((l*(4*l))^2) by ring.
   apply Z.pow_le_mono_l. unfold muL;nia. }
 pose proof (lamNext_ge l L).
 eapply Z.le_trans with (16*(2^14*((2*l)^4)^2)).
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;[lia|].
   apply Z.pow_le_mono_l;lia.
 - replace (16*(2^14*((2*l)^4)^2)) with (2^26*l^8) by ring.
   apply Z.mul_le_mono_nonneg;try apply Z.pow_nonneg;try apply Z.pow_le_mono_r;lia.
Qed.
Lemma prepaid_high k i V X :
 (7<=k)%nat -> covers k i V 9 ->
 lamNext (lamT i)*X=childWeight (PL k (S i)) (lamT i) V ->
 X<threshold k (S i).
Proof.
 intros K [B A] E.
 change (2^34*lamT i^9*V<=row_scale k i) in A.
 pose proof (price_coefficient k i V ltac:(lia)) as H.
 rewrite <-E in H.
 set (u:=lamNext (lamT i)) in *.
 pose proof (lamNext_ge _ (lamT_ge i)) as L. fold u in L.
 assert (T:16*(2^14*u^2)*V<=row_scale k i).
 { eapply Z.le_trans;[|exact A]. apply Z.mul_le_mono_nonneg_r;[lia|].
   exact (prepaid_cost _ (lamT_ge i)). }
 pose proof (threshold_room k (S i) ltac:(lia)) as Bound.
 assert (G:16*X<=row_scale k (S i)).
 { apply (proj2 (Z.mul_le_mono_pos_l _ _ _ (scale_pos k i))).
   apply (proj2 (Z.mul_le_mono_pos_l _ _ u ltac:(lia))).
   replace (u*(row_scale k i*(16*X))) with (16*(u*X*row_scale k i)) by ring.
   eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[lia|exact H]|].
   replace (16*(2^14*u^3*V*row_scale k (S i))) with
     (u*(16*(2^14*u^2)*V*row_scale k (S i))) by ring.
   apply Z.mul_le_mono_nonneg_l;[lia|].
   apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos k (S i));lia|exact T]. }
 lia.
Qed.
