From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma power_cap p q t a j :
 0<=p -> 0<=q -> 0<=t -> 0<=a<=j ->
 4*p+12<=j -> 2*q<=j -> 2*t+2<=j ->
 5*(4^(2*p+6))^2+16*4^q+178*a+53+20*4^t+7936*16^q+6*q+20+3*4^(2*t+2)<=4^(j+10).
Proof.
 intros. assert (V:forall z,z<=j -> 4^z<=4^j) by (intros;apply Z.pow_le_mono_r;lia).
 assert (B:j<4^j) by (apply Z.pow_gt_lin_r;lia).
 rewrite <-Z.pow_mul_r by lia. replace (16^q) with (4^(2*q)) by (rewrite Z.pow_mul_r by lia;reflexivity).
 rewrite (Z.pow_add_r 4 j) by lia. change (4^10) with 1048576.
 pose proof (V ((2*p+6)*2) ltac:(lia)). pose proof (V q ltac:(lia)). pose proof (V t ltac:(lia)).
 pose proof (V (2*q) ltac:(lia)). pose proof (V (2*t+2) ltac:(lia)). lia.
Qed.
