From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma initial_amount x X Y V l :
 0<x -> 0<X -> 2^35<=l<=2^36 ->
 2^105*Y*X<=V*x<=2^109*Y*X ->
 2^2140*Y<=x<=2^2141*Y ->
 2^2066*V<=l*X /\ l*X<=2^2072*V.
Proof.
 intros P Q [L U] [B C] [E F].
 pose proof (Z.mul_le_mono_nonneg_r _ _ X (Z.lt_le_incl _ _ Q) E).
 pose proof (Z.mul_le_mono_nonneg_r _ _ X (Z.lt_le_incl _ _ Q) F).
 split.
 - eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_r;[(clear - Q;lia)|exact L]].
   apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)). nia.
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[(clear - Q;lia)|exact U]|].
   apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)). clear - B H0;nia.
Qed.
