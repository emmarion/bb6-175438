From L3 Require lin3e257_gate lin3e27_geo lin3e305_room lin3e316_place lin3e318_ratio lin3e321_band lin3e321_compare lin3e322_limits lin3e322_scale lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_fin.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e321_band lin3e321_compare lin3e305_room lin3e40_w4 lin3e318_ratio lin3e322_limits lin3e316_place lin3e257_gate lin3e322_scale lin3e41_fin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT muL vL unit_size lin3e9_unit.AP lin3e227_upper.tollL num deno.
Theorem marker_tests ka a b c r V :
 let d:=d3K ka a b c in
 (3<=ka)%nat -> 2*kapT ka 1<=lamT 1*unit_size ka ->
 V=vL (lamT 1) (kapT ka 1) r ->
 num 11*V<=deno 11 249*unit_size ka ->
 deno 12 900*unit_size ka<=num 12*V ->
 num 13*V<=deno 13 4000*unit_size ka ->
 deno 14 15000*unit_size ka<=num 14*V ->
 roomR d r 11 /\ ~roomR d r 12 /\ place_guard d r 14.
Proof.
 intros d K Half -> A B C T.
 assert (Large:10000<=lamT 1) by (vm_compute;discriminate).
 pose proof (lamT_ge 1) as L.
 destruct (gates_regular (PL ka 2) (lamT 1) (kapT ka 1) (regPL ka 2 K) Large
    (kap_all ka 1 K) Half) as (U & W & X & Y).
 split.
 - exact (cap_up (lamT 1) (kapT ka 1) r _ 11 249 (unit_size ka) L U A).
 - split.
   + exact (proj1 (Z.lt_nge _ _) (cap_strict (lamT 1) (kapT ka 1) r _ 12 900 (unit_size ka) L ltac:(clear;lia) W B)).
   + split.
     * right. exact (cap_up (lamT 1) (kapT ka 1) r _ 13 4000 (unit_size ka) L X C).
     * exact (over_bound d r 14 _ L (cap_down (lamT 1) (kapT ka 1) r _ 14 15000 (unit_size ka) L Y T)).
Qed.
