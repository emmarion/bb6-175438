From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma amount_interval x X Y V l b :
 74<=b -> 0<x -> 0<X -> 2^35<=l<=2^36 ->
 2^105*Y*X<=V*x<=2^109*Y*X ->
 2^b*Y<=x<=2^(b+1)*Y ->
 2^(b-74)*V<=l*X /\ l*X<=2^(b-68)*V.
Proof.
 intros H P Q [L U] [B C] [E F].
 pose proof (Z.mul_le_mono_nonneg_r _ _ X (Z.lt_le_incl _ _ Q) E) as R.
 pose proof (Z.mul_le_mono_nonneg_r _ _ X (Z.lt_le_incl _ _ Q) F) as T.
 split.
 - eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_r;[lia|exact L]].
   apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
   rewrite <- (Z.mul_assoc _ V x).
   eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact C]|].
   rewrite !Z.mul_assoc,<-Z.pow_add_r by lia.
   replace (b-74+109) with (35+b) by ring. rewrite Z.pow_add_r by lia.
   replace (2^35*2^b*Y*X) with (2^35*(2^b*Y*X)) by ring.
   replace (2^35*X*x) with (2^35*(x*X)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[lia|exact U]|].
   apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
   rewrite <- (Z.mul_assoc _ V x).
   eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact B]].
   rewrite !Z.mul_assoc,<-Z.pow_add_r by lia.
   replace (b-68+105) with (36+(b+1)) by ring. rewrite Z.pow_add_r by lia.
   replace (2^36*2^(b+1)*Y*X) with (2^36*(2^(b+1)*Y*X)) by ring.
   replace (2^36*X*x) with (2^36*(x*X)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
