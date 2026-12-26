From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma move_upper l m k i V x :
 0<l -> 0<m -> 0<=k -> 0<=i -> 0<=x ->
 l*l^k<=m^k ->
 1000*m^(i+k)*V<=6900*l^(i+k)*l*x ->
 1000*m^i*(l*V)<=6900*l^i*l*x.
Proof.
 intros L M K I X B H.
 rewrite !Z.pow_add_r in H by lia.
 apply (Z.mul_le_mono_pos_l _ _ (m^k) (Z.pow_pos_nonneg m k M K)).
 replace (m^k*(1000*m^i*(l*V))) with (l*(1000*(m^i*m^k)*V)) by ring.
 eapply Z.le_trans;[exact (Z.mul_le_mono_nonneg_l _ _ l ltac:(lia) H)|].
 replace (l*(6900*(l^i*l^k)*l*x)) with (l*l^k*(6900*l^i*l*x)) by ring.
 apply Z.mul_le_mono_nonneg_r;[|exact B].
 repeat apply Z.mul_nonneg_nonneg;lia.
Qed.
Lemma move_lower l m k i V x :
 0<l -> 0<m -> 0<=k -> 0<=i -> 0<=x ->
 4*m^k<=5*(l*l^k) ->
 15000*l^(i+k)*l*x<=1000*m^(i+k)*V ->
 12000*l^i*l*x<=1000*m^i*(l*V).
Proof.
 intros L M K I X B H.
 rewrite !Z.pow_add_r in H by lia.
 apply (Z.mul_le_mono_pos_l _ _ (m^k) (Z.pow_pos_nonneg m k M K)).
 replace (m^k*(1000*m^i*(l*V))) with (l*(1000*(m^i*m^k)*V)) by ring.
 eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg_l _ _ l ltac:(lia) H)].
 replace (l*(15000*(l^i*l^k)*l*x)) with (5*(l*l^k)*(3000*l^i*l*x)) by ring.
 replace (m^k*(12000*l^i*l*x)) with (4*m^k*(3000*l^i*l*x)) by ring.
 apply Z.mul_le_mono_nonneg_r;[|exact B].
 repeat apply Z.mul_nonneg_nonneg;lia.
Qed.
