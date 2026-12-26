From Coq Require Import Arith Lia ZArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma below_rate V R p b x g :
 0<=V -> 0<=R -> 0<=p -> 0<=b -> 0<=x ->
 V*2^p<=2^b*R -> g<=2^x -> 4+x+b<=p ->
 16*(g*V)<=R.
Proof.
 intros B Y P A X H U I.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (Z.pow_pos_nonneg 2 p ltac:(lia) P))).
 replace (16*(g*V)*2^p) with (16*(g*(V*2^p))) by ring.
 transitivity (16*(2^x*(2^b*R))).
 2: { replace (16*(2^x*(2^b*R))) with (2^4*2^x*2^b*R) by ring.
      rewrite (Z.mul_comm R), <-!Z.pow_add_r by lia.
      apply Z.mul_le_mono_nonneg_r;[exact Y|apply Z.pow_le_mono_r;lia]. }
 apply Z.mul_le_mono_nonneg_l;[lia|].
 transitivity (2^x*(V*2^p)).
 - apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact U].
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact H].
Qed.
Lemma above_rate V R p a x g :
 0<=V -> 0<=R -> 0<=p -> 0<=a -> 0<=x ->
 2^a*R<=V*2^p -> 2^x<=g -> 4+p<=x+a ->
 16*R<=g*V.
Proof.
 intros B Y P A X H L I.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (Z.pow_pos_nonneg 2 p ltac:(lia) P))).
 rewrite <- (Z.mul_assoc g).
 transitivity (2^x*(2^a*R)).
 - replace (16*R*2^p) with (2^4*2^p*R) by ring. rewrite Z.mul_assoc.
   rewrite <-!Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_r;[exact Y|apply Z.pow_le_mono_r;lia].
 - apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;lia|exact L| |exact H].
   apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact Y].
Qed.
