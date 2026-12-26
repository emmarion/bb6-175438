From L3 Require lin3e316_place lin3e322_half lin3e434_base lin3e437_inst lin3e437_six lin3e438_guard lin3e438_numbers.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e316_place lin3e322_half lin3e437_six lin3e437_inst lin3e434_base lin3e438_numbers.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e27_geo.muL lin3e27_geo.vL lin3e321_band.unit_size lin3e9_unit.AP lin3e227_upper.tollL lin3e321_compare.num lin3e321_compare.deno.
From L3 Require Import lin3e438_guard.
Theorem place93 : place_guard (secondD 6) (secondR 2) 93.
Proof.
 exact (place_after 6 13 14 3 (secondR 2) weight6 92 ltac:(lia)
   (transfer_half 6 ltac:(lia) (proj2 (proj2 (proj2 start_six)))) eq_refl marker92 marker93).
Qed.
Local Opaque lin3e318_probe.choice place_guard.
