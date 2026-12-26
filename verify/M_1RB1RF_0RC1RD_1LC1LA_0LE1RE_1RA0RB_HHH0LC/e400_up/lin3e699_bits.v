From Coq Require Import Arith Lia ZArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma upper_extra l g h v A B t :
 0<=l -> 0<=g -> 0<=h -> 0<=v -> 0<=A -> 0<=B -> 0<=t ->
 l^g<=2^A -> l^h*t<=2^B -> l^(g*v+h)*t<=2^(A*v+B).
Proof.
 intros L G H V P Q N X Y.
 rewrite !Z.pow_add_r, !Z.pow_mul_r by nia. rewrite <-Z.mul_assoc.
 apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg. apply Z.pow_nonneg;lia.
 - apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact X].
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact N].
 - exact Y.
Qed.
