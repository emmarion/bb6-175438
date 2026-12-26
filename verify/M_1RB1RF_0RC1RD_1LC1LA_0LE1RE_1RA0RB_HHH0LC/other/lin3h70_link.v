From L3 Require lin3e549_bounds lin3h15_e504_hist lin3h16_e511_scale lin3h22_values.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e223_place lin3e302_pure lin3e304_many lin3e549_second lin3h15_base lin3h68_root lin3e38_k2 lin3h68_price.
From Coq Require Import List.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation am b ka u := (@lin3h22_values.amountAt b ka u).
Lemma wt_power u : lin3h22_values.wt u=lam3^Z.of_nat u*(muL lam2*lam2^2).
Proof.
 unfold lin3h22_values.wt. pose proof (mass_powers lam2 u) as H.
 replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat in H by lia. exact H.
Qed.
Lemma amount_price (b:Line) ka u :
 (7<=ka)%nat -> (ka+7<=@lin3h16_e511_scale.spanT b 2)%nat -> limitL b ka (lin3e549_bounds.callDate u) ->
 vL lam3 (kap3K ka) (am b ka u)=lam3^Z.of_nat u*basePriceL b ka.
Proof.
 intros K S0 L. rewrite (@lin3h22_values.amount_value b ka u K S0 L),wt_power.
 unfold basePriceL,startMassL.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat)) (factor (upperP ka) lam2)
  (lam3^Z.of_nat u) (muL lam2) (lam2^2). intros. ring.
Qed.
Lemma second_threshold ka :
 threshold ka 1=vL (lamT 1) (kapT ka 1) ((4^Z.of_nat (PL ka 2)-(12*Z.of_nat (PL ka 2)+16))/4+1).
Proof. reflexivity. Qed.
