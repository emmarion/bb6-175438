From L3 Require lin3e134_tok lin3e223_place lin3e224_class lin3e224_guard lin3e259_block lin3e308_clock lin3e308_narrow lin3e309_factors lin3e309_orbit lin3e321_poly lin3e321_quad lin3e321_rate lin3e35_kap lin3e38_sz.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e309_factors lin3e38_sz lin3e134_tok lin3e224_class lin3e224_guard lin3e223_place lin3e308_narrow lin3e308_clock lin3e309_orbit lin3e321_poly lin3e321_rate lin3e35_kap lin3e321_quad.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma meter196 : close (1000*2^270*meter 5 8 196) (1593*base_power 5).
Proof. unfold close. split;[|split];apply Z.leb_le;vm_compute;reflexivity. Qed.
Definition rk := 1000*2^270.
Definition rd := 16*65536.
Definition rc := magC*163200*1593.
Definition rs := 1000*rd*rk.
Definition sizeR ka := 4^Z.of_nat (upperP ka).
Local Opaque rk magC lin3e27_geo.lam2.
Theorem root_product x w b y m t :
 w=16*b^4 -> x=65536*w^4 ->
 close m (magC*w^3) -> close t (163200*b^3) -> close (rk*y) (1593*b) ->
 995*rc*x<=rs*(m*(t*y))<=1005*rc*x.
Proof.
 intros W X M T Y.
 pose proof (quad _ _ _ _ _ _ 1 1 M T Y ltac:(unfold close;lia)) as Q.
 assert (E:rc*x=rd*((magC*w^3*(163200*b^3))*(1593*b*1))).
 { unfold rc,rd. rewrite X,W. ring. }
 replace (995*rc*x) with (995*(rc*x)) by ring.
 replace (1005*rc*x) with (1005*(rc*x)) by ring.
 rewrite E.
 set (p:=(magC*w^3*(163200*b^3))*(1593*b*1)) in *.
 replace (995*(rd*p)) with (rd*(995*p)) by ring.
 replace (1005*(rd*p)) with (rd*(1005*p)) by ring.
 replace (rs*(m*(t*y))) with (rd*(1000*((m*t)*(rk*y*1)))) by (unfold rs;ring).
 assert (U:0<=rd) by (unfold rd;lia).
 exact (conj (Z.mul_le_mono_nonneg_l _ _ _ U (proj1 Q)) (Z.mul_le_mono_nonneg_l _ _ _ U (proj2 Q))).
Qed.
Local Opaque meter tok mag.
Lemma root_band ka A Q :
 (3<=ka)%nat -> lin3e224_class.largeExp ka (lin3e259_block.indexAt A Q) (lin3e259_block.waitingAt A Q) ->
 close (rk*meter ka A Q) (1593*base_power ka) ->
 995*rc*sizeR ka<=rs*root_value ka A Q<=1005*rc*sizeR ka.
Proof.
 intros K E Y.
 assert (B:1024<=base_power ka) by exact (proj1 (lin3e134_tok.A_big ka K)).
 assert (W:1024<=4^Z.of_nat (PK ka)) by (pose proof (lin3e38_sz.A_big _ (regP ka K));lia).
 rewrite (value_factor _ _ _ K E),mag_form,<- (Z.mul_assoc 17 _ _),
   (Z.mul_comm (meter _ _ _)),(Z.mul_assoc 17 _ _),token_form by exact K.
 exact (root_product _ _ _ _ _ _ (base_four ka) (raised_power ka) (mag_near _ W) (tok_near _ B) Y).
Qed.
Lemma root196 : 995*rc*sizeR 5<=rs*root_value 5 8 196<=1005*rc*sizeR 5.
Proof. exact (root_band 5 8 196 ltac:(lia) (five_exp 196) meter196). Qed.
