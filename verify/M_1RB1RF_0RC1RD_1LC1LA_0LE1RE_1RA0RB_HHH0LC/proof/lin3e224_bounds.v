From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import c4_to_e30_gen.
Import lin3e26_step.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma slope_bound a :
 1000000<=a ->
 1000000*a^3<=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4<=
 100000000000000*a^3.
Proof.
 intro A. nia.
Qed.
Lemma balance_bound a p x c s :
 1000000<=a -> 3*p<=a ->
 0<=x -> 0<=c ->
 1<=vv c x -> 100000000000000000000*vv c x<=a ->
 1000000*a^3<=s<=100000000000000*a^3 ->
 let r:=18*p+17-64*a+267911425*x+1050633*c+s*(267911425*vv c x) in
 9*(4*p+8)+111<=r /\ 12*(4*p+8)+16+4*r<=65536*a^4.
Proof.
 intros A Q X C V W S r.
 assert (L:a<=a^3) by nia.
 assert (U:s*vv c x<=100000000000000*a^3*vv c x)
   by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (a^3) ltac:(lia) W) as B.
 replace (a^3*(100000000000000000000*vv c x))
   with (100000000000000000000*(a^3*vv c x)) in B by ring.
 assert (T:s<=s*vv c x) by (clear - A S U V W;nia).
 unfold vv in *. lia.
Qed.
