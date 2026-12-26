From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma move_up_many l m f k i V x :
 0<l -> 0<m -> 0<=f -> 0<=k -> 0<=i -> 0<=x ->
 f*l^k<=m^k ->
 1000*m^(i+k)*V<=6900*l^(i+k)*l*x ->
 1000*m^i*(f*V)<=6900*l^i*l*x.
Proof.
 intros L M F K I X B H.
 rewrite !Z.pow_add_r in H by lia.
 apply (Z.mul_le_mono_pos_l _ _ (m^k) (Z.pow_pos_nonneg m k M K)).
 replace (m^k*(1000*m^i*(f*V))) with (f*(1000*(m^i*m^k)*V)) by ring.
 eapply Z.le_trans;[exact (Z.mul_le_mono_nonneg_l _ _ f F H)|].
 replace (f*(6900*(l^i*l^k)*l*x)) with (f*l^k*(6900*l^i*l*x)) by ring.
 apply Z.mul_le_mono_nonneg_r;[|exact B].
 repeat apply Z.mul_nonneg_nonneg;lia.
Qed.
Lemma move_down_many l m f k i V x :
 0<l -> 0<m -> 0<=f -> 0<=k -> 0<=i -> 0<=x ->
 4*m^k<=5*(f*l^k) ->
 15000*l^(i+k)*l*x<=1000*m^(i+k)*V ->
 12000*l^i*l*x<=1000*m^i*(f*V).
Proof.
 intros L M F K I X B H.
 rewrite !Z.pow_add_r in H by lia.
 apply (Z.mul_le_mono_pos_l _ _ (m^k) (Z.pow_pos_nonneg m k M K)).
 replace (m^k*(1000*m^i*(f*V))) with (f*(1000*(m^i*m^k)*V)) by ring.
 eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg_l _ _ f F H)].
 replace (f*(15000*(l^i*l^k)*l*x)) with (5*(f*l^k)*(3000*l^i*l*x)) by ring.
 replace (m^k*(12000*l^i*l*x)) with (4*m^k*(3000*l^i*l*x)) by ring.
 apply Z.mul_le_mono_nonneg_r;[|exact B].
 repeat apply Z.mul_nonneg_nonneg;lia.
Qed.
Lemma fractional_powers p q n i :
 0<p -> p<=q -> 0<=i<=n -> 4*q^n<=5*p^n ->
 p^i<=q^i /\ 4*q^i<=5*p^i.
Proof.
 intros P Q I H.
 split;[apply Z.pow_le_mono_l;lia|].
 apply (Z.mul_le_mono_pos_r _ _ (q^(n-i)) (Z.pow_pos_nonneg q (n-i) ltac:(lia) ltac:(lia))).
 rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia. replace (i+(n-i)) with n by lia.
 eapply Z.le_trans;[exact H|].
 replace (5*p^n) with (5*p^i*p^(n-i)) by
  (rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia;replace (i+(n-i)) with n by lia;reflexivity).
 apply Z.mul_le_mono_nonneg_l.
 - apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - apply Z.pow_le_mono_l;lia.
Qed.
Lemma slide_range l m d n i :
 0<l -> 0<=d -> 0<=i<=n ->
 l*l^d<=m^d -> 4*(m^d)^n<=5*(l*l^d)^n ->
 l^i*l^(d*i)<=m^(d*i) /\ 4*m^(d*i)<=5*(l^i*l^(d*i)).
Proof.
 intros L D I H R.
 pose proof (fractional_powers (l*l^d) (m^d) n i
   (Z.mul_pos_pos _ _ L (Z.pow_pos_nonneg _ _ L D)) H I R) as T.
 rewrite !Z.pow_mul_r by lia. rewrite Z.pow_mul_l in T. exact T.
Qed.
