From L3 Require lin3e437_inst_run.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_pure lin3e223_place lin3e321_band lin3e321_compare lin3e434_base lin3e438_band lin3e437_inst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lam2 weight6 factor input_weight muL upperP.
From L3 Require Import lin3e438_compare.
Lemma six_link :
 (lamNext lam2*lam2^418)*weight6=muL lam2^417*send_weight 6 6708 1675.
Proof.
 rewrite lin3e437_inst_run.actual_second. unfold send_weight.
 generalize (factor (upperP 6) lam2),(muL lam2^417),(input_weight 6 6708 1675). intros. ring.
Qed.
Local Transparent lam2 muL.
Lemma up6 j b :
 num j*muL lam2^417*(1005*sixC)<=sixR*(lamNext lam2*lam2^418)*deno j b ->
 num j*weight6<=deno j b*unit_size 6.
Proof.
 refine (compare_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 six_band) six_link).
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - unfold unit_size. apply Z.pow_nonneg;lia.
 - apply Z.pow_nonneg;unfold muL,lam2;lia.
 - unfold num. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.pow_nonneg;vm_compute;discriminate.
Qed.
Lemma down6 j b :
 sixR*(lamNext lam2*lam2^418)*deno j b<=num j*muL lam2^417*(995*sixC) ->
 deno j b*unit_size 6<=num j*weight6.
Proof.
 refine (compare_down _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 six_band) six_link).
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - unfold unit_size. apply Z.pow_nonneg;lia.
 - apply Z.pow_nonneg;unfold muL,lam2;lia.
 - unfold num. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.pow_nonneg;vm_compute;discriminate.
Qed.
