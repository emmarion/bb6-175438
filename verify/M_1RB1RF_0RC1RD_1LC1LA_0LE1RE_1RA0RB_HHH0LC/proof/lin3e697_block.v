From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma block_up l g h v A B :
 0<=l -> 0<=g -> 0<=h -> 0<=v -> 0<=A -> 0<=B ->
 l^g<=2^A -> l^h<=2^B -> l^(g*v+h)<=2^(A*v+B).
Proof.
 intros L G H V P Q X Y.
 rewrite !Z.pow_add_r, !Z.pow_mul_r by nia.
 apply Z.mul_le_mono_nonneg;try apply Z.pow_nonneg;try apply Z.pow_nonneg;try lia.
 apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact X].
Qed.
Lemma block_down l g h v A B t :
 0<=l -> 0<=g -> 0<=h -> 0<=v -> 0<=A -> 0<=B ->
 2^A<=l^g -> 2^B<=l^h*t -> 2^(A*v+B)<=l^(g*v+h)*t.
Proof.
 intros L G H V P Q X Y.
 rewrite !Z.pow_add_r, !Z.pow_mul_r by nia. rewrite <-Z.mul_assoc.
 apply Z.mul_le_mono_nonneg;try apply Z.pow_nonneg;try apply Z.pow_nonneg;try lia.
 apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact X].
Qed.
