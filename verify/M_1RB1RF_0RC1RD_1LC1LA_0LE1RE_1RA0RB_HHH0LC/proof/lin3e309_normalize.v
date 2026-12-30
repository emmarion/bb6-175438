From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3e309_rate.
(* The two cubics see different units. With a = 16*x^4 their
   product has degree fifteen in x. *)
Lemma normalized x a : 2^64<=x -> a=16*x^4 ->
 cL20*4096*x^15<=
  1021*267911425^2*(128*a*255-1)*(2048*a^2*261375-1)*(17*((20*x+1)*(480*x^2-1)))
 <=cM10*cT10*4096*x^15.
Proof.
 intros X E. assert (A:2^64<=a) by (rewrite E;nia).
 pose proof (magnification a A) as M. pose proof (token_factor x X) as T.
 replace (cL20*4096*x^15) with (cLow*a^3*(163200*x^3)) by (unfold cL20;rewrite E;ring).
 replace (cM10*cT10*4096*x^15) with (cM10*a^3*(cT10*x^3)) by (rewrite E;ring).
 split;apply Z.mul_le_mono_nonneg;unfold cLow,cM10,cT10 in *;lia.
Qed.
