From Coq Require Import Arith Lia ZArith.
From L3 Require Import e237_to_xx0_contact e311_to_e525_entry e83_to_e105_model lin3e27_geo.
Import lin3e309_factors lin3e83_law lin3e547_product lin3e547_amount.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
(* Apply the lower estimate to the selected marker multiplier. *)
Theorem mass_above k I e :
 (4<=k)%nat -> 0<=I ->
 lam2*(e*2^32)*base_power k<=I*(cL20*4096*Yq k 20 5) ->
 e*lam2*root_power k<=I*startMass k.
Proof.
 intros K I0 H. rewrite root_units. pose proof (proj1 (start_band k K)) as S.
 set (x:=base_power k) in *.
 assert (X:0<x) by (unfold x,base_power,pK;apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ x X)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (x^16) (Z.pow_nonneg x 16 ltac:(lia)) H) as U.
 pose proof (Z.mul_le_mono_nonneg_l _ _ I I0 S) as V.
 clear - U V. nia.
Qed.
