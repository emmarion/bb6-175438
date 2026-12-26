From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e321_poly lin3e321_rate.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pair_close a b c d :
 0<=b -> 0<=d -> 999*b<=1000*a<=1001*b -> 999*d<=1000*c<=1001*d ->
 0<=b*d /\ 998001*(b*d)<=1000000*(a*c)<=1002001*(b*d).
Proof.
 intros B D H J. split;[apply Z.mul_nonneg_nonneg;assumption|].
 assert (P:999*b*(999*d)<=1000*a*(1000*c)) by (apply Z.mul_le_mono_nonneg;lia).
 assert (Q:1000*a*(1000*c)<=1001*b*(1001*d)) by (apply Z.mul_le_mono_nonneg;lia).
 nia.
Qed.
Lemma quad a b c d e f g h :
 close a b -> close c d -> close e f -> close g h ->
 995*((b*d)*(f*h)) <= 1000*((a*c)*(e*g)) <= 1005*((b*d)*(f*h)).
Proof.
 intros [B X] [D Y] [F W] [H V].
 destruct (pair_close a b c d B D X Y) as [P R].
 destruct (pair_close e f g h F H W V) as [Q S].
 set (x:=a*c) in *. set (y:=b*d) in *. set (z:=e*g) in *. set (u:=f*h) in *.
 clearbody x y z u.
 assert (Lo:998001*y*(998001*u)<=1000000*x*(1000000*z)) by (apply Z.mul_le_mono_nonneg;lia).
 assert (Hi:1000000*x*(1000000*z)<=1002001*y*(1002001*u)) by (apply Z.mul_le_mono_nonneg;lia).
 nia.
Qed.
Definition Kscale := 1000*2^414.
Definition Dscale := 16*65536^2.
Definition Cscale := gainC lam2*magC*163200*1631.
Local Opaque Kscale magC gainC lam2.
Theorem combined x w b y g m t :
 w=16*b^4 -> x=65536*w^4 ->
 close g (gainC lam2*x^3) -> close m (magC*w^3) ->
 close t (163200*b^3) -> close (Kscale*y) (1631*b) ->
 995*Cscale*(65536*x^4)<=1000*Dscale*Kscale*(g*(m*(t*y)))<=1005*Cscale*(65536*x^4).
Proof.
 intros W X G M T Y.
 pose proof (quad _ _ _ _ _ _ _ _ G M T Y) as Q.
 assert (E: Cscale*(65536*x^4)=Dscale*((gainC lam2*x^3*(magC*w^3))*(163200*b^3*(1631*b)))).
 { unfold Cscale,Dscale. rewrite X,W. ring. }
 replace (995*Cscale*(65536*x^4)) with (995*(Cscale*(65536*x^4))) by ring.
 replace (1005*Cscale*(65536*x^4)) with (1005*(Cscale*(65536*x^4))) by ring.
 rewrite E.
 set (p:=(gainC lam2*x^3*(magC*w^3))*(163200*b^3*(1631*b))) in *.
 replace (995*(Dscale*p)) with (Dscale*(995*p)) by ring.
 replace (1005*(Dscale*p)) with (Dscale*(1005*p)) by ring.
 replace (1000*Dscale*Kscale*(g*(m*(t*y)))) with (Dscale*(1000*((g*m)*(t*(Kscale*y))))) by ring.
 assert (U:0<=Dscale) by (unfold Dscale;lia).
 exact (conj (Z.mul_le_mono_nonneg_l _ _ _ U (proj1 Q)) (Z.mul_le_mono_nonneg_l _ _ _ U (proj2 Q))).
Qed.
