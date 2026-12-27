From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e310_joint.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma token_exponent k i t n p : 0<=p -> 0<=k -> 0<n -> 4*n<=t<=4*n+2 ->
 0<=4*i-6-8*t ->
 2^68*(1479*(87+30*4^k)*1021^t*2^(4*i-6-8*t))*muL lam2^n < 2^p*lam2^n ->
 4*i+2*t+2*k+77+n+15*(n/16)<=p.
Proof.
 intros P K N T E H.
 assert (U:0<=n/16) by (apply Z.div_pos;lia).
 assert (C:2^(15+2*k)<=1479*(87+30*4^k)).
 { rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2^2) with 4.
   pose proof (Z.pow_nonneg 4 k ltac:(lia)). lia. }
 pose proof (token_growth t n N T) as B.
 assert (F:2^(4*i+2*t+2*k+76+n+15*(n/16))<2^p).
 { apply (Z.mul_lt_mono_pos_r (lam2^n));[apply Z.pow_pos_nonneg;unfold lam2;lia|].
   eapply Z.le_lt_trans;[|exact H].
   replace (4*i+2*t+2*k+76+n+15*(n/16))
     with (68+(15+2*k)+(4*i-6-8*t)+(10*t-1+n+15*(n/16))) by lia.
   rewrite (Z.pow_add_r 2 (_+_+_) (10*t-1+_+_)) by (clear - E K N P T U;lia).
   rewrite (Z.pow_add_r 2 (68+_) (4*i-6-8*t)), (Z.pow_add_r 2 68) by (clear - E K N P;lia).
   rewrite <- Z.mul_assoc.
   eapply Z.le_trans with
    (2^68*(1479*(87+30*4^k))*2^(4*i-6-8*t)*(1021^t*muL lam2^n)).
   - apply Z.mul_le_mono_nonneg.
     + repeat first [apply Z.mul_nonneg_nonneg|apply Z.pow_nonneg|(clear;lia)].
     + apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
       apply Z.mul_le_mono_nonneg_l;[lia|exact C].
     + apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold lam2;lia.
     + exact B.
   - apply Z.eq_le_incl;ring. }
 apply Z.pow_lt_mono_r_iff in F;lia.
Qed.
