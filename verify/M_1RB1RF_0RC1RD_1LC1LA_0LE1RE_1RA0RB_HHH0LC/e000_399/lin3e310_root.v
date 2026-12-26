From L3 Require lin3e224_class lin3e259_block lin3e259_index lin3e27_geo lin3e302_test lin3e308_narrow lin3e309_cost lin3e309_factors lin3e309_limit lin3e310_price.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e224_class lin3e27_geo lin3e259_block lin3e308_narrow lin3e259_index lin3e302_test lin3e309_factors lin3e309_limit lin3e309_cost lin3e310_price.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma doubled n : 0<n -> 2*lam2^n<=muL lam2^n.
Proof.
 intro N. transitivity ((2*lam2)^n).
 - rewrite Z.pow_mul_l by lia.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;unfold lam2;lia|].
   change 2 with (2^1) at 1. apply Z.pow_le_mono_r;lia.
 - apply Z.pow_le_mono_l;unfold muL,lam2;lia.
Qed.
Local Opaque lin3e38_k2.kap2K currentR lin3e38_fin.M2K vL meter base_power root_power.
Lemma root_price ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) -> 0<=currentR ka A Q ->
 (0<markerAt A Q)%nat -> root_fits ka A Q ->
 2^68*meter ka A Q*muL lam2^Z.of_nat (markerAt A Q) <
 base_power ka*lam2^Z.of_nat (markerAt A Q).
Proof.
 intros K E R N F. destruct (ratio_positive _ _ _ K E) as (P & X & V).
 unfold root_fits in F. rewrite exact_fit in F by (unfold lam2;lia).
 exact (price_cut _ _ _ _ _ _ _ P X (proj1 (power_positive (markerAt A Q)))
  (doubled (Z.of_nat (markerAt A Q)) ltac:(clear -N;lia)) V
  (root_cap _ _ _ R) (proj1 (root_ratio _ _ _ K E)) F).
Qed.
