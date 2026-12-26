From L3 Require lin3e257_gate lin3e27_geo lin3e316_place lin3e321_band lin3e321_compare lin3e39_inst lin3e39_link lin3e41_fin lin3e442_gate.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e321_band lin3e321_compare lin3e39_link lin3e316_place lin3e257_gate lin3e41_fin lin3e442_gate.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shift74 : price_shift (lamT 1) 74.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Local Opaque lamT kapT muL vL lin3e9_unit.AP num deno place_guard.
Theorem scaled_placement ka a b c r V i k :
 let d:=d3K ka a b c in
 (3<=ka)%nat -> 2*kapT ka 1<=lamT 1*unit_size ka ->
 V=vL (lamT 1) (kapT ka 1) r ->
 price_shift (lamT 1) (Z.of_nat k) ->
 num (i+k)*V<=deno (i+k) 6900*unit_size ka ->
 deno (S i+k) 15000*unit_size ka<=num (S i+k)*V ->
 place_guard d (scaleR d r) (S i).
Proof.
 intros d K Half Eq Rate A B.
 destruct (shift_bounds i k V (unit_size ka) ltac:(unfold unit_size;apply Z.pow_nonneg;lia)
   Rate A B) as [U D].
 refine (place_at_lower_toll ka a b c (scaleR d r) (lamT 1*V) i K Half _ U D).
 rewrite Eq. exact (eq_sym (vL_scG (lamT 1) (kapT ka 1) r)).
Qed.
Local Opaque scaleR unit_size.
