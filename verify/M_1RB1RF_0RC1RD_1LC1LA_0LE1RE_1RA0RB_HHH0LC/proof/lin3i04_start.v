From Coq Require Import Arith Lia ZArith.
From L3 Require Import e221_to_e308_gate e237_to_xx0_contact e311_to_e525_entry e37_to_e127_toti
 e38_to_e38_fin e83_to_e105_model d0_to_e18_cycle lin3e35_kap.
Import lin3e20_zone lin3e223_place lin3e38_k2 lin3e309_factors lin3e83_law
 lin3e547_product lin3e547_amount lin3e38_fin lin3e305_room.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Definition N1 := cM10*cT10*4096*2^22.
Definition N2 := 68317413375*(2^20-1)*2^32.
(* Compare the two prices after scaling their coefficients by a and b.
   Integer cross multiplication avoids rounding their ratio. *)
Theorem sharp_limit ka a b : (4<=ka)%nat -> 0<=a -> 0<=b ->
 a*Yq ka 20 5*N1<=b*(N2*base_power ka) ->
 a*startMass ka<=b*limitMass ka.
Proof.
 intros K A B H. pose proof (proj2 (start_band ka K)) as U.
 pose proof (proj1 (proj2 (lin3e547_bounds.ceiling_bounds ka K))) as L.
 rewrite (root_units ka),Z.mul_assoc in L. fold N2 in L. set (x:=base_power ka) in *.
 assert (X:0<x) by (unfold x,base_power;apply Z.pow_pos_nonneg;unfold pK;lia).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ (x*2^22) ltac:(lia))).
 pose proof (Z.mul_le_mono_nonneg_l _ _ a A U) as AU.
 pose proof (Z.mul_le_mono_nonneg_l _ _ b B L) as BL.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (x^16) (Z.pow_nonneg x 16 ltac:(lia)) H) as C.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x (Z.lt_le_incl _ _ X) BL) as BLX.
 unfold N1 in C. clear - AU BLX C. nia.
Qed.
