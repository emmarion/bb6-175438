From L3 Require lin3e134_tok lin3e224_class lin3e224_guard lin3e308_gate lin3e309_factors lin3e321_poly lin3e321_quad lin3e321_rate lin3e324_norm lin3e35_kap lin3e38_sz lin3e434_base lin3e438_band.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e309_factors lin3e38_sz lin3e134_tok lin3e224_class lin3e224_guard lin3e321_poly lin3e321_rate lin3e35_kap lin3e321_quad lin3e434_base lin3e324_norm lin3e438_band lin3e308_gate.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition root_c a:=magC*163200*a.
Definition root_s u:=1000*rd*u.
Theorem root_product_at a u x w b y m t :
 w=16*b^4 -> x=65536*w^4 ->
 close m (magC*w^3) -> close t (163200*b^3) -> close (u*y) (a*b) ->
 995*(root_c a)*x<=(root_s u)*(m*(t*y))<=1005*(root_c a)*x.
Proof.
 intros W X M T Y.
 pose proof (quad _ _ _ _ _ _ 1 1 M T Y ltac:(unfold close;lia)) as Q.
 assert (E:(root_c a)*x=rd*((magC*w^3*(163200*b^3))*(a*b*1))).
 { unfold root_c,rd. rewrite X,W. ring. }
 replace (995*(root_c a)*x) with (995*((root_c a)*x)) by ring.
 replace (1005*(root_c a)*x) with (1005*((root_c a)*x)) by ring.
 rewrite E.
 set (p:=(magC*w^3*(163200*b^3))*(a*b*1)) in *.
 replace (995*(rd*p)) with (rd*(995*p)) by ring.
 replace (1005*(rd*p)) with (rd*(1005*p)) by ring.
 replace ((root_s u)*(m*(t*y))) with (rd*(1000*((m*t)*(u*y*1)))) by (unfold root_s;ring).
 assert (U:0<=rd) by (unfold rd;lia).
 exact (conj (Z.mul_le_mono_nonneg_l _ _ _ U (proj1 Q)) (Z.mul_le_mono_nonneg_l _ _ _ U (proj2 Q))).
Qed.
Local Opaque lin3e308_narrow.meter tok mag.
Lemma band_at ka i t a u :
 (3<=ka)%nat -> largeExp ka i t ->
 close (u*amount ka i t) (a*base_power ka) ->
 995*(root_c a)*sizeR ka<=(root_s u)*input_weight ka i t<=1005*(root_c a)*sizeR ka.
Proof.
 intros K E Y.
 assert (B:1024<=base_power ka) by exact (proj1 (lin3e134_tok.A_big ka K)).
 assert (W:1024<=4^Z.of_nat (PK ka)) by (pose proof (lin3e38_sz.A_big _ (regP ka K));lia).
 rewrite (weight_formula _ _ _ K E),mag_form,<- (Z.mul_assoc 17 _ _),
   (Z.mul_comm (amount _ _ _)),(Z.mul_assoc 17 _ _),token_form by exact K.
 exact (root_product_at a u _ _ _ _ _ _ (base_four ka) (raised_power ka) (mag_near _ W) (tok_near _ B) Y).
Qed.
Lemma meter800 : close (1000*2^915*amount 6 6772 1691) (1215*base_power 6).
Proof. unfold close. split;[|split];apply Z.leb_le;(match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
Definition c800 := root_c 1215.
Definition s800 := root_s (1000*2^915).
Definition v800 := input_weight 6 6772 1691.
Lemma band800 : 995*c800*sizeR 6<=s800*v800<=1005*c800*sizeR 6.
Proof.
 exact (band_at 6 6772 1691 1215 (1000*2^915) ltac:(lia)
   ltac:(unfold largeExp;vm_compute;discriminate) meter800).
Qed.
