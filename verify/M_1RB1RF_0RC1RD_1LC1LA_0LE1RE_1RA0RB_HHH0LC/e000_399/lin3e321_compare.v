From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma compare_up a b c d f g x y z :
 0<c -> 0<d -> 0<=x -> 0<=f -> 0<=g ->
 c*y<=a*x -> d*z=f*y -> g*f*a<=c*d*b ->
 g*z<=b*x.
Proof.
 intros C D X F G H E J.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (c*d) (Z.mul_pos_pos _ _ C D))).
 replace (c*d*(g*z)) with (g*(c*(d*z))) by ring. rewrite E.
 replace (g*(c*(f*y))) with (g*f*(c*y)) by ring.
 eapply Z.le_trans;[exact (Z.mul_le_mono_nonneg_l _ _ _ (Z.mul_nonneg_nonneg _ _ G F) H)|].
 rewrite !Z.mul_assoc. exact (Z.mul_le_mono_nonneg_r _ _ _ X J).
Qed.
Lemma compare_down a b c d f g x y z :
 0<c -> 0<d -> 0<=x -> 0<=f -> 0<=g ->
 a*x<=c*y -> d*z=f*y -> c*d*b<=g*f*a ->
 b*x<=g*z.
Proof.
 intros C D X F G H E J.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (c*d) (Z.mul_pos_pos _ _ C D))).
 replace (c*d*(g*z)) with (g*(c*(d*z))) by ring. rewrite E.
 replace (g*(c*(f*y))) with (g*f*(c*y)) by ring.
 eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg_l _ _ _ (Z.mul_nonneg_nonneg _ _ G F) H)].
 rewrite !Z.mul_assoc. exact (Z.mul_le_mono_nonneg_r _ _ _ X J).
Qed.
Definition num j := 1000*muL (lamT 1)^Z.of_nat j.
Definition deno j b := b*lamT 1^Z.of_nat j*lamT 1.
