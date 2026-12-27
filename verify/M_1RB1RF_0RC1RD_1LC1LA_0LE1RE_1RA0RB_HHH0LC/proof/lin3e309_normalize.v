From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma normalized x a Y M T : 1024<=x -> a=16*x^4 -> 0<Y ->
 2^108*a^3<=M<=2^111*a^3 ->
 2^17*x^3<=T<=2^18*x^3 ->
 let X:=65536*a^4 in let V:=M*T*Y in
 2^105*Y*X<=V*x<=2^109*Y*X.
Proof.
 intros B A P [M0 M1] [T0 T1] X V.
 assert (D:0<=a) by (rewrite A; apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 assert (U:0<=2^108*a^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 assert (W:0<=2^17*x^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 unfold X,V. split.
 - transitivity (2^108*a^3*(2^17*x^3)*Y*x).
   + rewrite A. apply Z.le_refl || (apply Z.eq_le_incl;ring).
   + apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_r;[lia|].
     apply Z.mul_le_mono_nonneg;lia.
 - transitivity (2^111*a^3*(2^18*x^3)*Y*x).
   + apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_r;[lia|].
     apply Z.mul_le_mono_nonneg;lia.
   + rewrite A. apply Z.eq_le_incl;ring.
Qed.
