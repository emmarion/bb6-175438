From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sandwich t a x e e' b u s h r d :
 1000000 <= x -> 0 <= a -> t=46*a+12 -> 1+3*t<=x ->
 15*e=4096*(x*x)-480*(x*(76+160*a))-76 ->
 e-e'=32*(x*(828+1440*a)) ->
 0<=b -> b<=e+4 ->
 80*(x*x) <= u -> u <= 16*x*e+32*x ->
 0 <= s <= 48*x ->
 0<=h -> 3*h=4*x-1 ->
 0<=r -> 3*(r+4)<=10*(256*(x*x)-1) ->
 d = 16*u+b+s+2*(t+2)-24*h+15*t-530*a-43-e'-6*t-24-r ->
 100*(x*x) <= d /\ d <= 80000*(x*x)*x.
Proof.
 intros X A T L E F B C U V S H I R J D.
 assert (Y: 0<= x*(76+160*a)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Z: 0<= x*(828+1440*a)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (E1:e<=274*(x*x)) by lia.
 assert (E2: e'<=274*(x*x)) by lia.
 assert (C1:x*(76+160*a)<=x*(2*x)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C2:x*(828+1440*a)<=x*(20*x)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (x*(2*x)) with (2*(x*x)) in C1 by ring.
 replace (x*(20*x)) with (20*(x*x)) in C2 by ring.
 assert (E3: -80000*(x*x)<=e') by lia.
 assert (X1:1000000*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (X2:1000000*(x*x)<=x*x*x) by (rewrite (Z.mul_assoc 1000000); apply Z.mul_le_mono_nonneg_r;lia).
 assert (V1:16*x*e<=16*x*(274*(x*x))) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (16*x*(274*(x*x))) with (4384*(x*x*x)) in V1 by ring.
 lia.
Qed.
Lemma wide_scale x i e z :
 1000000<=x -> 16*(x*x)<=i ->
 15*z=30*(16*(x*x)-1)-8*((16*(x*x))*(16*(x*x))-1) ->
 e=16*(16*(x*x)*i+z)+16 ->
 80000*(x*x)*x+100*x<e.
Proof.
 intros H I Z E.
 assert (L:1000000*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (K:1000000*(x*x)<=x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 assert (M: 16*(x*x)*(16*(x*x)) <= 16*(x*x)*i) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (N:1000000*(x*x*x) <= x*x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 replace (16*(x*x)*(16*(x*x))) with (256*(x*x*x*x)) in M,Z by ring.
 lia.
Qed.
