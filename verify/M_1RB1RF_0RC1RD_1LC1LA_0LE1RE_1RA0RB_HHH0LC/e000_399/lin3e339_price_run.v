From L3 Require lin3e227_upper lin3e257_gate lin3e313_five lin3e316_cross lin3e319_cut lin3e320_five lin3e321_band lin3e321_compare_run lin3e321_numbers lin3e322_half lin3e339_price lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e320_five lin3e321_band lin3e321_numbers lin3e227_upper lin3e319_cut lin3e316_cross lin3e313_five lin3e257_gate lin3e41_tow lin3e322_half.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e27_geo.muL lin3e27_geo.vL lin3e9_unit.AP tollL lin3e321_compare.num lin3e321_compare.deno.
From L3 Require Import lin3e339_price.
Theorem middle_price :
 fits_before row5 middle_cash 14 (5*unit_size 5) /\
 4*unit_size 5<=outR row5 middle_cash 14-tollL (dP row5)<8*unit_size 5.
Proof.
 refine (middle_bounds 5 12 13 3 middle_cash mid_value ltac:(lia) middle_half eq_refl marker13 _ _).
 - apply lin3e321_compare_run.down. apply Z.leb_le. vm_compute. reflexivity.
 - apply lin3e321_compare_run.up. apply Z.leb_le. vm_compute. reflexivity.
Qed.
