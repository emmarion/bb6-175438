From L3 Require lin3e27_geo lin3e39_inst lin3e550_gain lin3e555_order lin3e698_pair.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e550_gain lin3e555_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e549_second.basePrice lin3e309_factors.base_power lin3e309_factors.root_power lin3e547_product.startMass lin3e83_law.pK lam3 lin3e302_pure.factor.
From L3 Require Import lin3e698_pair.
Local Open Scope Z_scope.
Local Opaque lin3e549_normal.accepts lin3e554_source.initialUpper.
Local Open Scope Z_scope.
Lemma back_two l u j :
 2<=l -> (j+2<=u)%nat -> gainAt l u (j+2)<=16*gainAt l u j.
Proof.
 intros L U. unfold gainAt.
 replace (u-j)%nat with (u-(j+2)+2)%nat by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2.
 pose proof (Z.pow_nonneg (muL l) (Z.of_nat j) ltac:(unfold muL;lia)).
 pose proof (Z.pow_nonneg l (Z.of_nat (u-(j+2))) ltac:(lia)).
 replace (muL l^Z.of_nat j*muL l^2*l^Z.of_nat (u-(j+2))) with
   (l^Z.of_nat (u-(j+2))*muL l^Z.of_nat j*muL l^2) by ring.
 replace (16*(muL l^Z.of_nat j*(l^Z.of_nat (u-(j+2))*l^2))) with
   (l^Z.of_nat (u-(j+2))*muL l^Z.of_nat j*(16*l^2)) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|unfold muL;nia].
Qed.
Lemma first_room_gain : 2^125126<=gainAt lam3 840 418.
Proof.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ 16 ltac:(lia))).
 change 16 with (2^4). rewrite <- Z.pow_add_r by lia.
 exact (Z.le_trans _ _ _ first_high (back_two lam3 840 418 (proj1 high_scale) ltac:(lia))).
Qed.
Lemma low_zero u : gainAt lam3 u 0<=2^(148*Z.of_nat u).
Proof.
 unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0.
 rewrite Z.pow_0_r,Z.mul_1_l,Z.pow_mul_r by lia.
 apply Z.pow_le_mono_l;pose proof high_scale;lia.
Qed.
