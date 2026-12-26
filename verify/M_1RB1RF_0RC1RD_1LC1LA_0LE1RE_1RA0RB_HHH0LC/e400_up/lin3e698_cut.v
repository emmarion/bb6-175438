From L3 Require lin3e27_geo lin3e305_room lin3e305_transfer lin3e309_factors lin3e39_inst lin3e549_curve lin3e549_gate lin3e549_normal lin3e549_second lin3e550_gain lin3e555_order lin3e698_rate lin3e698_scale lin3e83_law.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e83_law lin3e305_room lin3e305_transfer lin3e309_factors lin3e549_second lin3e549_gate lin3e549_normal lin3e549_curve lin3e550_gain lin3e555_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque basePrice row_scale base_power root_power lin3e547_product.startMass pK lam3 lin3e302_pure.factor.
From L3 Require Import lin3e698_rate lin3e698_scale.
Local Open Scope Z_scope.
Local Opaque lin3e304_many.threshold accepts.
Lemma small_test l u j V M :
 2<=l -> (j<=u)%nat -> gainAt l u j*V<M ->
 priceTest l M (l^Z.of_nat u*V) j.
Proof.
 intros L J B. unfold priceTest.
 replace (Z.of_nat u) with (Z.of_nat j+Z.of_nat (u-j)) by lia.
 rewrite Z.pow_add_r by lia.
 apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ (Z.pow_pos_nonneg l (Z.of_nat j) ltac:(lia) ltac:(lia)))) in B.
 unfold gainAt in B.
 replace (muL l^Z.of_nat j*(l^Z.of_nat j*l^Z.of_nat (u-j)*V))
   with (l^Z.of_nat j*(muL l^Z.of_nat j*l^Z.of_nat (u-j)*V)) by ring. exact B.
Qed.
Local Transparent pK accepts base_power.
Lemma second_low k u x :
 (7<=k)%nat -> 0<=x -> 4+x+(587+2*Z.of_nat k)<=pK k ->
 gainAt lam3 u (u/2)<=2^x -> accepts k u.
Proof.
 intros K X H G.
 pose proof (proj2 (second_band k ltac:(lia))) as B. unfold base_power in B.
 pose proof (below_rate _ _ (pK k) (587+2*Z.of_nat k) _ _ (Z.lt_le_incl _ _ (base_positive k ltac:(lia)))
   (Z.lt_le_incl _ _ (scale_pos k 1)) ltac:(unfold pK;lia) (Z.add_nonneg_nonneg 587 (2*Z.of_nat k) ltac:(lia) ltac:(lia))
   X B G H) as L.
 apply small_test;[exact (proj1 high_scale)|pose proof (Nat.Div0.mul_div_le u 2);lia|].
 pose proof (threshold_room k 1 ltac:(lia)). lia.
Qed.
Lemma second_high k u x :
 (7<=k)%nat -> 0<=x -> 4+pK k<=x+(568+2*Z.of_nat k) ->
 2^x<=gainAt lam3 u (u/2) ->
 16*row_scale k 1<=gainAt lam3 u (u/2)*basePrice k.
Proof.
 intros K X H G.
 pose proof (proj1 (second_band k ltac:(lia))) as B. unfold base_power in B.
 exact (above_rate _ _ (pK k) (568+2*Z.of_nat k) _ _ (Z.lt_le_incl _ _ (base_positive k ltac:(lia)))
   (Z.lt_le_incl _ _ (scale_pos k 1)) ltac:(unfold pK;lia) ltac:(lia) X B G H).
Qed.
