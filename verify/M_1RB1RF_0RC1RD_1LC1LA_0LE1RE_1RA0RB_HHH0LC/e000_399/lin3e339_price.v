From L3 Require lin3e227_upper lin3e257_gate lin3e27_geo lin3e305_room lin3e316_cross lin3e318_ratio lin3e321_band lin3e321_compare lin3e322_scale lin3e336_bounds lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_fin lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e321_band lin3e321_compare lin3e305_room lin3e40_w4 lin3e227_upper lin3e318_ratio lin3e316_cross lin3e257_gate lin3e41_tow lin3e322_scale lin3e41_fin lin3e336_bounds.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT muL vL lin3e9_unit.AP tollL num deno.
Lemma middle_bounds ka a b c r V :
 let d:=d3K ka a b c in
 (3<=ka)%nat -> 2*kapT ka 1<=lamT 1*unit_size ka ->
 V=vL (lamT 1) (kapT ka 1) r ->
 num 13*V<=deno 13 4000*unit_size ka ->
 deno 14 15200*unit_size ka<=num 14*V ->
 num 14*V<=deno 14 16000*unit_size ka ->
 fits_before d r 14 (5*unit_size ka) /\
 4*unit_size ka<=outR d r 14-tollL (dP d)<8*unit_size ka.
Proof.
 intros d K Half -> H J U.
 assert (Large:10000<=lamT 1) by (vm_compute;discriminate).
 pose proof (lamT_ge 1) as L.
 destruct (price_room (PL ka 2) (lamT 1) (kapT ka 1) (regPL ka 2 K) Large
    (kap_all ka 1 K) Half) as (W & T & V & Z0).
 split.
 - exact (cap_up _ _ _ _ _ _ _ L W H).
 - pose proof (over_bound d r 14 _ L (cap_down _ _ _ _ _ _ _ L T J)) as Lo.
   pose proof (under d r 14 _ L (cap_up _ _ _ _ _ _ _ L V U)) as Hi.
   fold (unit_size ka) in Lo,Hi,Z0. change (dP d) with (PL ka 2). clear -Lo Hi Z0. lia.
Qed.
