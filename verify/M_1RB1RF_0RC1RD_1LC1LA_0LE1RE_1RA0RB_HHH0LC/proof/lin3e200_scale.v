From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_scale x i e z :
 1000000<=x -> 16*(x*x)<=i ->
 15*z=30*(16*(x*x)-1)-8*((16*(x*x))*(16*(x*x))-1) ->
 e=16*(16*(x*x)*i+z)+16 ->
 200000*(x*x)*x+100*x<e.
Proof.
 intros H I Z E.
 assert (L:1000000*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (K:1000000*(x*x)<=x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 assert (M: 16*(x*x)*(16*(x*x)) <= 16*(x*x)*i) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (N:1000000*(x*x*x) <= x*x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 replace (16*(x*x)*(16*(x*x))) with (256*(x*x*x*x)) in M,Z by ring.
 lia.
Qed.
