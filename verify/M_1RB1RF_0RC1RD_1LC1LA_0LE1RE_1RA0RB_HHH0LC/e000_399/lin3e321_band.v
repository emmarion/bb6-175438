From L3 Require lin3e259_block.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_pure lin3e309_factors lin3e38_sz lin3e38_lvl lin3e134_tok lin3e224_class lin3e224_guard lin3e223_place lin3e20_zone lin3e308_narrow lin3e308_clock lin3e309_orbit lin3e305_transfer lin3e321_poly lin3e321_rate lin3e35_kap lin3e321_quad.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Rscale := 1000*Dscale*Kscale.
Definition transfer ka A Q :=
 factor (upperP ka) lam2*root_value ka A Q.
Definition unit_size ka := 4^Z.of_nat (PL ka 2).
Local Opaque Kscale magC gainC lam2 meter factor tok mag.
Lemma scaled_transfer ka A Q :
 (3<=ka)%nat -> lin3e224_class.largeExp ka (lin3e259_block.indexAt A Q) (lin3e259_block.waitingAt A Q) ->
 close (Kscale*meter ka A Q) (1631*base_power ka) ->
 995*Cscale*unit_size ka<=Rscale*transfer ka A Q<=1005*Cscale*unit_size ka.
Proof.
 intros K E Y.
 assert (B:1024<=base_power ka) by exact (proj1 (lin3e134_tok.A_big ka K)).
 assert (W:1024<=4^Z.of_nat (PK ka)) by (pose proof (lin3e38_sz.A_big _ (regP ka K));lia).
 assert (X:1024<=4^Z.of_nat (upperP ka)).
 { pose proof (lin3e38_sz.A_big _ (regPL ka 1 K)) as T.
   change (1000000<=4^Z.of_nat (upperP ka)) in T. lia. }
 unfold transfer. rewrite (value_factor _ _ _ K E),mag_form,<- (Z.mul_assoc 17 _ _),
   (Z.mul_comm (meter _ _ _)),(Z.mul_assoc 17 _ _),token_form by exact K.
 unfold unit_size. change (PL ka 2) with (Pnx (upperP ka)). rewrite quartic_size.
 exact (combined _ _ _ _ _ _ _ (base_four ka) (raised_power ka)
   (gain_near _ X) (mag_near _ W) (tok_near _ B) Y).
Qed.
Lemma five_band :
 995*Cscale*unit_size 5<=Rscale*transfer 5 8 192<=1005*Cscale*unit_size 5.
Proof. exact (scaled_transfer 5 8 192 ltac:(lia) (five_exp 192) meter192). Qed.
