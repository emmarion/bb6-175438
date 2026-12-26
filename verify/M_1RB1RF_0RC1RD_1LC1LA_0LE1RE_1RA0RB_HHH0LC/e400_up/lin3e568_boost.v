From L3 Require lin3e27_geo lin3e302_positive lin3e302_pure lin3e549_gate lin3e555_order lin3e566_weight lin3e568_gain.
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
From L3 Require Import lin3e302_pure lin3e549_gate lin3e566_weight lin3e555_order lin3e302_positive.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lam3 factor lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e568_gain.
Local Open Scope Z_scope.
Lemma gain_floor H h m :
 2<=H -> (m<=h)%nat -> H^Z.of_nat h*2^Z.of_nat m<=gainAt H h m.
Proof.
 intros L M. unfold gainAt.
 replace (H^Z.of_nat h) with (H^Z.of_nat m*H^Z.of_nat (h-m))
   by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 rewrite (Z.mul_comm (H^Z.of_nat m)).
 replace (H^Z.of_nat (h-m)*H^Z.of_nat m*2^Z.of_nat m)
    with ((H*2)^Z.of_nat m*H^Z.of_nat (h-m)) by (rewrite Z.pow_mul_l;ring).
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma age_lead l u j h m :
 2<=l -> (2*h<=j /\ j+2*h<=u)%nat -> (m<=h)%nat ->
 muL l^Z.of_nat (u-4*h)<=2^Z.of_nat m ->
 gainAt l u j<=gainAt (lamNext l) h m.
Proof.
 intros L J B M.
 eapply Z.le_trans;[exact (growth_cap l u h j L J)|].
 eapply Z.le_trans;[|exact (gain_floor _ h m (lamNext_ge _ L) B)].
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof (lamNext_ge _ L);lia|exact M].
Qed.
Theorem child_lead P l V T U u j h m :
 2<=l -> 0<V -> U<=factor P l*T ->
 (2*h<=j /\ j+2*h<=u)%nat -> (m<=h)%nat ->
 muL l^Z.of_nat (u-4*h)<=2^Z.of_nat m ->
 priceTest (lamNext l) U (lamNext l^Z.of_nat h*childWeight P l V) m ->
 priceTest l T (l^Z.of_nat u*V) j.
Proof.
 intros L B C J D A.
 rewrite !price_gain by (try apply lamNext_ge;lia).
 intro Y. pose proof (factor_pos P l L) as R.
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ R)).
 eapply Z.lt_le_trans;[|exact C]. eapply Z.le_lt_trans;[|exact Y].
 unfold childWeight.
 replace (factor P l*(gainAt l u j*V)) with (gainAt l u j*(factor P l*V)) by ring.
 apply Z.mul_le_mono_nonneg.
 - unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia.
 - exact (age_lead l u j h m L J D A).
 - apply Z.mul_nonneg_nonneg;lia.
 - apply Z.mul_le_mono_nonneg_l;[lia|].
   assert (I:1<=l^3) by (pose proof (Z.pow_pos_nonneg l 3 ltac:(lia) ltac:(lia));lia).
   assert (F:1<=muL l) by (clear - L;unfold muL;lia).
   rewrite Z.mul_assoc. transitivity (1*V);[lia|].
   apply Z.mul_le_mono_nonneg_r;[lia|clear - F I;nia].
Qed.
