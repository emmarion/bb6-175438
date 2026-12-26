From L3 Require lin3e27_geo lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e555_order lin3e566_weight lin3e598_upper lin3e641_cost lin3e641_seed.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e304_many lin3e305_room lin3e566_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e555_order lin3e598_upper lin3e641_seed lin3e641_cost.
Local Open Scope Z_scope.
Lemma covers_child k i V a W :
 covers k i V (bound_age (S a)) ->
 0<W<=childWeight (PL k (S i)) (lamT i) V ->
 covers k (S i) W (bound_age a).
Proof.
 intros [B H] [P U]. split;[exact P|].
 set (j:=Z.of_nat (bound_age a)).
 assert (J:9<=j) by (unfold j;destruct a;cbn [bound_age];lia).
 pose proof (lamT_ge (S i)) as L.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;
   [apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|exact U]|].
 refine (price_transfer k i V (2*j+16) j ltac:(lia) ltac:(lia) ltac:(lia) _).
 replace (Z.of_nat (bound_age (S a))) with (4*j+12) in H by (unfold j;cbn [bound_age];lia).
 eapply Z.le_trans;[|exact H]. apply Z.mul_le_mono_nonneg_r;[lia|].
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;pose proof (lamT_ge i);lia|].
 apply Z.pow_le_mono_r;lia.
Qed.
Lemma covers_regular k i V a :
 covers k i V (bound_age (S a)) ->
 covers k (S i) (childWeight (PL k (S i)) (lamT i) V) (bound_age a).
Proof.
 intro H. apply (covers_child _ _ _ _ _ H). split;[apply child_positive;[apply lamT_ge|exact (proj1 H)]|lia].
Qed.
Lemma gain_cost l h : 2<=l ->
 16*gainAt l h (h/2)<=2^(2*Z.of_nat h+16)*l^Z.of_nat h.
Proof.
 intro L.
 unfold gainAt. set (u:=(h/2)%nat).
 assert (U:(u<=h)%nat) by (unfold u;apply Nat.div_le_upper_bound;lia).
 eapply Z.le_trans with (16*((4*l)^Z.of_nat u*l^Z.of_nat (h-u))).
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.pow_le_mono_l;unfold muL;lia.
 - rewrite Z.pow_mul_l, <-(Z.mul_assoc _ (l^Z.of_nat u)), <-Z.pow_add_r by lia.
   rewrite Z.mul_assoc.
   replace (Z.of_nat u+Z.of_nat (h-u)) with (Z.of_nat h) by lia.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   change (2^4*(2^2)^Z.of_nat u<=2^(2*Z.of_nat h+16)).
   rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Theorem covered_price k i V h j :
 (3<=k)%nat -> covers k i V h -> (j<=h)%nat ->
 gainAt (lamT i) j (j/2)*V<threshold k i.
Proof.
 intros K [B H] J. pose proof (lamT_ge i) as L.
 assert (Q:0<16) by lia. apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 eapply Z.le_lt_trans;[|exact (threshold_room k i K)].
 rewrite Z.mul_assoc. eapply Z.le_trans;[|exact H].
 apply Z.mul_le_mono_nonneg_r;[lia|].
 eapply Z.le_trans;[exact (gain_cost _ _ L)|].
 apply Z.mul_le_mono_nonneg;try apply Z.pow_nonneg;try apply Z.pow_le_mono_r;lia.
Qed.
