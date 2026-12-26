From L3 Require lin3e27_geo lin3e549_gate lin3e555_order.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e549_gate lin3e555_order.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lam3 lin3e302_pure.factor lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma price_gain l T V u j :
 2<=l -> (j<=u)%nat ->
 (priceTest l T (l^Z.of_nat u*V) j <-> gainAt l u j*V<T).
Proof.
 intros L J. unfold priceTest,gainAt.
 replace (muL l^Z.of_nat j*(l^Z.of_nat u*V)) with
   (l^Z.of_nat j*(muL l^Z.of_nat j*l^Z.of_nat (u-j)*V)).
 - symmetry. apply Z.mul_lt_mono_pos_l. apply Z.pow_pos_nonneg;lia.
 - replace (l^Z.of_nat u) with (l^Z.of_nat j*l^Z.of_nat (u-j))
     by (rewrite <-Z.pow_add_r by lia;f_equal;lia). ring.
Qed.
Lemma growth_cap l u h j :
 2<=l -> (2*h<=j /\ j+2*h<=u)%nat ->
 gainAt l u j<=lamNext l^Z.of_nat h*muL l^Z.of_nat (u-4*h).
Proof.
 intros L [A B].
 assert (V:l<=muL l) by (unfold muL;lia).
 unfold gainAt,lamNext.
 rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia.
 replace (Z.of_nat j) with (2*Z.of_nat h+Z.of_nat (j-2*h)) by lia.
 replace (Z.of_nat (u-j)) with (2*Z.of_nat h+Z.of_nat (u-j-2*h)) by lia.
 replace (Z.of_nat (u-4*h)) with (Z.of_nat (j-2*h)+Z.of_nat (u-j-2*h)) by lia.
 rewrite !Z.pow_add_r by lia.
 replace (muL l^(2*Z.of_nat h)*muL l^Z.of_nat (j-2*h)*
   (l^(2*Z.of_nat h)*l^Z.of_nat (u-j-2*h))) with
   (l^(2*Z.of_nat h)*muL l^(2*Z.of_nat h)*
    (muL l^Z.of_nat (j-2*h)*l^Z.of_nat (u-j-2*h))) by ring.
 repeat apply Z.mul_le_mono_nonneg_l;try (apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia);
   try (apply Z.pow_nonneg;lia). apply Z.pow_le_mono_l;lia.
Qed.
