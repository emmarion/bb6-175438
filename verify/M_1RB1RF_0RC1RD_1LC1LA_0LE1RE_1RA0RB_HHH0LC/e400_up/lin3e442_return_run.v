From L3 Require lin3e316_place lin3e322_half lin3e434_base lin3e437_inst lin3e437_six lin3e438_numbers lin3e441_six lin3e442_return.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e316_place lin3e322_half lin3e437_six lin3e437_inst lin3e434_base lin3e438_numbers lin3e441_six.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e27_geo.muL lin3e27_geo.vL lin3e9_unit.AP lin3e321_compare.num lin3e321_compare.deno place_guard.
Local Opaque lin3e257_gate.scaleR secondR lin3e321_band.unit_size.
From L3 Require Import lin3e442_return.
Theorem place19 : place_guard (secondD 6) (returnCash 2) 19.
Proof.
 unfold returnCash,secondD.
 pose proof (scaled_placement 6 13 14 3 (secondR 2) weight6 18 74 ltac:(lia)
   (transfer_half 6 ltac:(lia) (proj2 (proj2 (proj2 start_six)))) eq_refl) as P.
 cbv zeta in P. change (18+74)%nat with 92%nat in P. change (S 18+74)%nat with 93%nat in P.
 change (Z.of_nat 74) with 74 in P. exact (P shift74 marker92 marker93).
Qed.
