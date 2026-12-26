From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e321_poly lin3e321_rate lin3e321_quad.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition constants a := gainC lam2*magC*163200*a.
Definition rescale b := 1000*Dscale*b.
Theorem combine_band a u x w b y g m t :
 w=16*b^4 -> x=65536*w^4 ->
 close g (gainC lam2*x^3) -> close m (magC*w^3) ->
 close t (163200*b^3) -> close (u*y) (a*b) ->
 995*(constants a)*(65536*x^4)<=1000*Dscale*u*(g*(m*(t*y)))<=1005*(constants a)*(65536*x^4).
Proof.
 intros W X G M T Y.
 pose proof (quad _ _ _ _ _ _ _ _ G M T Y) as Q.
 assert (E: (constants a)*(65536*x^4)=Dscale*((gainC lam2*x^3*(magC*w^3))*(163200*b^3*(a*b)))).
 { unfold constants,Dscale. rewrite X,W. ring. }
 replace (995*(constants a)*(65536*x^4)) with (995*((constants a)*(65536*x^4))) by ring.
 replace (1005*(constants a)*(65536*x^4)) with (1005*((constants a)*(65536*x^4))) by ring.
 rewrite E.
 set (p:=(gainC lam2*x^3*(magC*w^3))*(163200*b^3*(a*b))) in *.
 replace (995*(Dscale*p)) with (Dscale*(995*p)) by ring.
 replace (1005*(Dscale*p)) with (Dscale*(1005*p)) by ring.
 replace (1000*Dscale*u*(g*(m*(t*y)))) with (Dscale*(1000*((g*m)*(t*(u*y))))) by ring.
 assert (U:0<=Dscale) by (unfold Dscale;lia).
 exact (conj (Z.mul_le_mono_nonneg_l _ _ _ U (proj1 Q)) (Z.mul_le_mono_nonneg_l _ _ _ U (proj2 Q))).
Qed.
