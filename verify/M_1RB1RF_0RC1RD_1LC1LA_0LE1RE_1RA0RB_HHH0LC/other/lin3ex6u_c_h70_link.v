From L3 Require lin3e545_layout lin3e549_bounds lin3ex6u_c_h22_values lin3h15_e504_hist lin3h22_values lin3x15_pay.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e223_place lin3e302_pure lin3h15_base lin3h68_root lin3e38_k2 lin3h68_price.
From Coq Require Import List.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation am b ka u := (@lin3h22_values.amountAt b ka u).
Local Notation fits := lin3e545_layout.fitsRow.
From L3 Require Import lin3h70_link.
Lemma amount_price (b:Line) ka u :
 (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> limitL b ka (lin3e549_bounds.callDate u) ->
 vL lam3 (kap3K ka) (am b ka u)=lam3^Z.of_nat u*basePriceL b ka.
Proof.
 intros K S0 L. rewrite (@lin3ex6u_c_h22_values.amount_value b ka u K S0 L),wt_power.
 unfold basePriceL,startMassL.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat)) (factor (upperP ka) lam2)
  (lam3^Z.of_nat u) (muL lam2) (lam2^2). intros. ring.
Qed.
