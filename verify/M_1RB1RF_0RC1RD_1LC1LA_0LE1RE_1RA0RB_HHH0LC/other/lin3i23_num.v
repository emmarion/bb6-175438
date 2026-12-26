From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e555_order.
Local Open Scope Z_scope.
Lemma gain_num l u a b : 0<=a -> 0<=b -> Z.of_nat (u/2)=a -> Z.of_nat (u-u/2)=a+b ->
 gainAt l u (u/2)=(muL l*l)^a*l^b.
Proof.
 intros A B E F. unfold gainAt. rewrite E,F,Z.pow_mul_l,Z.pow_add_r by assumption. ring.
Qed.
Lemma gain_even l u a : 0<=a -> Z.of_nat (u/2)=a -> Z.of_nat (u-u/2)=a -> gainAt l u (u/2)=(muL l*l)^a.
Proof.
 intros A E F. rewrite (gain_num l u a 0 A ltac:(reflexivity) E ltac:(rewrite F;ring)).
 rewrite Z.pow_0_r. ring.
Qed.
