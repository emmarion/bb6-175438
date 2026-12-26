From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e321_compare lin3e324_norm lin3e324_price lin3e446_band.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque v800.
Lemma base_upper j :
 costR j*1*(1005*c800)<=s800*1*capR j 6900 ->
 costR j*v800<=capR j 6900*sizeR 6.
Proof.
 intro H.
 refine (compare_up _ _ _ _ _ _ _ _ _ _ Z.lt_0_1 _ _ _ (proj2 band800)
    (eq_refl (1*v800)) H).
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - unfold sizeR;apply Z.pow_nonneg;lia.
 - lia.
 - unfold costR;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold muL,lam2;lia].
Qed.
Lemma base_lower j :
 s800*1*capR j 15000<=costR j*1*(995*c800) ->
 capR j 15000*sizeR 6<=costR j*v800.
Proof.
 intro H.
 refine (compare_down _ _ _ _ _ _ _ _ _ _ Z.lt_0_1 _ _ _ (proj1 band800)
    (eq_refl (1*v800)) H).
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - unfold sizeR;apply Z.pow_nonneg;lia.
 - lia.
 - unfold costR;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold muL,lam2;lia].
Qed.
Lemma marker422 : costR 422*v800<=capR 422 6900*sizeR 6.
Proof. apply base_upper. apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma marker423 : costR 423*v800<=capR 423 6900*sizeR 6.
Proof. apply base_upper. apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma marker424 : capR 424 15000*sizeR 6<=costR 424*v800.
Proof. apply base_lower. apply Z.leb_le;vm_compute;reflexivity. Qed.
