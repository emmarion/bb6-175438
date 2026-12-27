(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e184_to_e227_upper e229_to_e302_slope e290_to_e549_weight e308_clock_to_five e309_factors_to_numbers e30_to_e40_chk
 e83_to_e89_tokj.
From L3 Require lin3e321_poly.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e321_rate.
Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e309_factors lin3e38_l1c lin3e83_law lin3e224_balance lin3e224_class lin3e308_narrow lin3e321_poly
 lin3e35_kap.
Definition gainC l :=
 let m:=muL l in let L:=lamNext l in
 spread l*((L-1)*2048*128*(l*m^3-m^2)).
Lemma expand_gain l x :
 let m:=muL l in let L:=lamNext l in
 multiplier l (128*x) (1024*x^2)=
 gainC l*x^3+(-(spread l*((L-1)*2048*(1+4*l)*m^2)))*x^2+
 (spread l*(128*m^2*(1-L)))*x+
 spread l*(l*m^3+(1+4*l)*m^2+L*4*m).
Proof. unfold gainC,multiplier,slope. cbv zeta. ring. Qed.
Lemma gain_near P : 1024<=4^Z.of_nat P ->
 close (factor P lam2) (gainC lam2*(4^Z.of_nat P)^3).
Proof.
 intro H. unfold factor.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 - rewrite expand_gain. apply cubic;[exact H|vm_compute;discriminate|vm_compute;discriminate].
 - rewrite <-Z.pow_mul_r by lia. change 1024 with (4^5).
   rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma token_form ka :
 17*(5*Bq ka-1)=tok (base_power ka).
Proof.
 unfold Bq,tok,base_power. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK ka) by (unfold pK;lia).
 rewrite !Z.pow_add_r by lia.
 rewrite (Z.mul_comm 3 (pK ka)),(Z.mul_comm 2 (pK ka)),!Z.pow_mul_r by lia.
 ring.
Qed.
Lemma mag_form ka : (3<=ka)%nat -> magnify ka=mag (4^Z.of_nat (PK ka)).
Proof.
 intro K. unfold magnify,upperSlope. rewrite (FF_A ka K). reflexivity.
Qed.
Lemma meter192 : close (1000*2^414*meter 5 8 192) (1631*base_power 5).
Proof.
 unfold close. split;[|split];apply Z.leb_le;vm_compute;reflexivity.
Qed.
End lin3e321_rate.

Module lin3e321_quad.
Import lin3e27_geo lin3e321_poly lin3e321_rate.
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
End lin3e321_quad.
