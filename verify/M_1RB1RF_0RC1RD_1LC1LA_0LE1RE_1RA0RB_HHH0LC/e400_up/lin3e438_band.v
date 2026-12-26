From L3 Require lin3e134_tok lin3e20_zone lin3e223_place lin3e224_class lin3e224_guard lin3e227_relay lin3e27_geo lin3e302_pure lin3e305_transfer lin3e308_gate lin3e309_factors lin3e321_band lin3e321_poly lin3e321_rate lin3e35_kap lin3e38_lvl lin3e38_sz lin3e434_base lin3e438_quad lin3e83_law lin3e92_inv.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_pure lin3e309_factors lin3e38_sz lin3e38_lvl lin3e83_law lin3e134_tok lin3e224_class lin3e224_guard lin3e223_place lin3e20_zone lin3e305_transfer lin3e321_poly lin3e321_rate lin3e35_kap lin3e321_band lin3e434_base lin3e308_gate lin3e92_inv lin3e227_relay lin3e438_quad.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition send_weight ka i t := factor (upperP ka) lam2*input_weight ka i t.
Lemma weight_formula ka i t :
 (3<=ka)%nat -> largeExp ka i t ->
 input_weight ka i t=magnify ka*(17*amount ka i t*(5*Bq ka-1)).
Proof.
 intros K E.
 assert (F:expOK i (2+t)) by (unfold expOK,largeExp in *;lia).
 unfold input_weight,balanceAt,amount.
 rewrite factor_balance,(vv_tok ka K i (2+t) ltac:(lia) F). reflexivity.
Qed.
Local Opaque lin3e321_quad.Kscale magC gainC lam2 lin3e308_narrow.meter factor tok mag.
Lemma scaled_send ka i t a u :
 (3<=ka)%nat -> largeExp ka i t ->
 close (u*amount ka i t) (a*base_power ka) ->
 995*constants a*unit_size ka<=rescale u*send_weight ka i t<=1005*constants a*unit_size ka.
Proof.
 intros K E Y.
 assert (B:1024<=base_power ka) by exact (proj1 (lin3e134_tok.A_big ka K)).
 assert (W:1024<=4^Z.of_nat (PK ka)) by (pose proof (lin3e38_sz.A_big _ (regP ka K));lia).
 assert (X:1024<=4^Z.of_nat (upperP ka)).
 { pose proof (lin3e38_sz.A_big _ (regPL ka 1 K)) as T.
   change (1000000<=4^Z.of_nat (upperP ka)) in T. lia. }
 unfold send_weight. rewrite (weight_formula _ _ _ K E),mag_form,<- (Z.mul_assoc 17 _ _),
   (Z.mul_comm (amount _ _ _)),(Z.mul_assoc 17 _ _),token_form by exact K.
 unfold unit_size. change (PL ka 2) with (Pnx (upperP ka)). rewrite quartic_size.
 exact (combine_band a u _ _ _ _ _ _ _ (base_four ka) (raised_power ka)
   (gain_near _ X) (mag_near _ W) (tok_near _ B) Y).
Qed.
Lemma meter792 : close (1000*2^1203*amount 6 6708 1675) (1273*base_power 6).
Proof.
 unfold close. split;[|split];apply Z.leb_le;(match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end).
Qed.
