From L3 Require lin3e257_gate lin3e313_five lin3e316_place lin3e319_cut lin3e320_five lin3e321_numbers lin3e322_guard lin3e322_half.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e320_five lin3e321_numbers lin3e319_cut lin3e316_place lin3e313_five lin3e257_gate lin3e322_half.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e27_geo.muL lin3e27_geo.vL lin3e321_band.unit_size lin3e9_unit.AP lin3e227_upper.tollL lin3e321_compare.num lin3e321_compare.deno.
From L3 Require Import lin3e322_guard.
Theorem middle_tests :
 roomR row5 middle_cash 11 /\ ~roomR row5 middle_cash 12 /\
 place_guard row5 middle_cash 14.
Proof.
 exact (marker_tests 5 12 13 3 middle_cash mid_value ltac:(lia) middle_half eq_refl
     marker11 marker12 marker13 marker14).
Qed.
