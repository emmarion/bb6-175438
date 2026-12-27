From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma magnification a s : 1000000<=a ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 2^108*a^3 <= 267911425*(267911425+255*267911425*s) <= 2^111*a^3.
Proof.
 intros A ->.
 assert (H:a*a<=a*a*a) by nia. nia.
Qed.
Lemma token_factor x : 1024<=x ->
 2^17*x^3<=17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1)<=2^18*x^3.
Proof. intros H. assert (D:x*x<=x*x*x) by nia. nia. Qed.
