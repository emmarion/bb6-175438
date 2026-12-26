From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e109_poly.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma polynomial_bound x f a w :
 1<=f -> 16*f<=x -> 5<=a -> 3*a+1<=x -> x<=w ->
 g75 65536 x f a <= 10^30*w^4 /\ H0 65536 x f a <= 10^30*w^4.
Proof.
 intros F X A B W.
 assert (P:x^4<=w^4) by (apply Z.pow_le_mono_l;lia).
 assert (L:x<=x^2) by nia.
 assert (M:x*f<=x^2) by nia.
 assert (N:x^2<=x^4) by (apply Z.pow_le_mono_r;lia).
 assert (R:0<=x^3) by (apply Z.pow_nonneg;lia).
 assert (S0:0<=x^3*f) by (apply Z.mul_nonneg_nonneg;lia).
 assert (U:0<=x^2*f) by (apply Z.mul_nonneg_nonneg;lia).
 assert (V:0<=x^2*a) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Y:0<=x*f) by (apply Z.mul_nonneg_nonneg;lia).
 rewrite g75_o,H0_o.
 set (xf:=x*f) in *. set (y:=x^3*f) in *. set (z:=x^2*f) in *.
 set (r:=x^2*a) in *. set (t:=x^2) in *. set (u:=x^3) in *.
 set (v:=x^4) in *. set (d:=w^4) in *. clearbody xf y z r t u v d.
 split;lia.
Qed.
