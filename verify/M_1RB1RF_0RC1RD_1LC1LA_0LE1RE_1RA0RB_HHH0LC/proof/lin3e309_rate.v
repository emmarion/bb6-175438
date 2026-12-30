From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* Sharp coefficients for the two cubics in the opening price. *)
Definition cM10 := 267911425*267911425*255*(2*1024*128*266863875)+1.
Definition cT10 := 163201.
Definition cLow := 267911425*267911425*255*(2*1024*128*266863875-1).
Definition cL20 := cLow*163200.
Lemma magnification a : 2^64<=a ->
 cLow*a^3<=1021*267911425^2*(128*a*255-1)*(2048*a^2*261375-1)<=cM10*a^3.
Proof. intro H. unfold cLow,cM10. nia. Qed.
Lemma token_factor x : 2^64<=x ->
 163200*x^3<=17*((20*x+1)*(480*x^2-1))<=cT10*x^3.
Proof. intro H. unfold cT10. nia. Qed.
