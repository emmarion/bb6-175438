From L3 Require lin3e321_band_run.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e321_quad lin3e320_five lin3e321_band lin3e321_compare.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma up j b :
 num j*muL lam2^101*(1005*Cscale)<=Rscale*(lamNext lam2*lam2^102)*deno j b ->
 num j*mid_value<=deno j b*unit_size 5.
Proof.
 refine (compare_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 five_band) lin3e321_band_run.five_link).
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - unfold unit_size. apply Z.pow_nonneg;lia.
 - apply Z.pow_nonneg;unfold muL,lam2;lia.
 - unfold num. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.pow_nonneg;vm_compute;discriminate.
Qed.
Lemma down j b :
 Rscale*(lamNext lam2*lam2^102)*deno j b<=num j*muL lam2^101*(995*Cscale) ->
 deno j b*unit_size 5<=num j*mid_value.
Proof.
 refine (compare_down _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 five_band) lin3e321_band_run.five_link).
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - unfold unit_size. apply Z.pow_nonneg;lia.
 - apply Z.pow_nonneg;unfold muL,lam2;lia.
 - unfold num. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.pow_nonneg;vm_compute;discriminate.
Qed.
