From L3 Require lin3e223_place lin3e27_geo lin3e302_pure lin3e309_factors lin3e320_five lin3e320_five_run lin3e321_band.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_pure lin3e309_factors lin3e223_place lin3e320_five.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e321_quad.Kscale lin3e321_poly.magC lin3e321_rate.gainC lam2 lin3e308_narrow.meter factor lin3e321_poly.tok lin3e321_poly.mag.
From L3 Require Import lin3e321_band.
Lemma five_link :
 (lamNext lam2*lam2^102)*mid_value=muL lam2^101*transfer 5 8 192.
Proof.
 rewrite lin3e320_five_run.actual_weight. unfold transfer. generalize (factor (upperP 5) lam2),(muL lam2^101),(root_value 5 8 192). intros. ring.
Qed.
