From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e310_price lin3e27_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma joint_cost n : 0<=n ->
 2^(41*n+15*(n/16))*lam2^n <= (1021^4*muL lam2)^n.
Proof.
 intro N. apply grouped_bound;[assumption|unfold lam2;lia| |];
 apply Z.leb_le;vm_compute;reflexivity.
Qed.
Lemma extra_cost r : 0<=r<=2 -> 2^(10*r) <= 2*1021^r.
Proof.
 intros R. assert (r=0 \/ r=1 \/ r=2) by lia.
 destruct H as [-> | [-> | ->]];apply Z.leb_le;vm_compute;reflexivity.
Qed.
Lemma token_growth t n : 0<n -> 4*n<=t<=4*n+2 ->
 2^(10*t-1+n+15*(n/16))*lam2^n <= 1021^t*muL lam2^n.
Proof.
 intros N T. pose proof (joint_cost n ltac:(lia)) as C.
 set (r:=t-4*n). assert (R:0<=r<=2) by (unfold r;lia).
 pose proof (extra_cost r R) as B.
 assert (K:0<=n/16) by (apply Z.div_pos;lia).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ 2 ltac:(lia))).
 rewrite Z.mul_assoc.
 replace (2*2^(10*t-1+n+15*(n/16))) with
   (2^(10*r)*2^(41*n+15*(n/16))).
 2:{ rewrite <- Z.pow_add_r by lia. rewrite <- Z.pow_succ_r by lia.
     f_equal. unfold r. lia. }
 rewrite <- Z.mul_assoc.
 eapply Z.le_trans with (2*1021^r*(1021^4*muL lam2)^n).
 - apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;lia|exact B| |exact C].
   apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold lam2;lia.
 - rewrite Z.pow_mul_l, <- Z.pow_mul_r by lia.
   replace t with (r+4*n) by (unfold r;lia).
   rewrite Z.pow_add_r by lia. apply Z.eq_le_incl;ring.
Qed.
