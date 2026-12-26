From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e237_value lin3e238_poly lin3e239_charge lin3e38_sz lin3e38_lvk lin3e42_fast lin3e229_hit lin3e257_div lin3e16_child lin3e336_class lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e340_fee lin3e340_bounds lin3e20_zone.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mark P g :=
 inGZ g (3%nat,2^(2*Z.of_nat P+4),2^(2*Z.of_nat P+5)).
Lemma child_power P :
 FF (pc3 P)*FF (pc3 P)=2^(2*Z.of_nat (Pnx P)+4).
Proof.
 unfold FF,pc3,Pnx. rewrite <- Z.pow_add_r by lia.
 change 4 with (2^2) at 1. rewrite <- Z.pow_mul_r by lia. f_equal. lia.
Qed.
Lemma child_mark P b c x g :
 RegA P -> Z.of_nat P mod 4=0 -> b mod 4=3 -> x mod 4=3 ->
 0<=b<=x -> 0<=c -> 4*x<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P ->
 Z.of_N g=hitCost P b c ->
 mark (Pnx P) (Z.to_N (token P x g)-2)%N.
Proof.
 intros R P4 B4 X4 B C X Y G.
 pose proof (proj1 R) as U. pose proof (proj1 U) as N0.
 pose proof (fee_form P b c x g U G) as V.
 pose proof (fee_mod _ _ _ _ _ _ _ _ P4 (charge_mod P R) B4 X4 V) as M.
 pose proof (net_limits _ _ _ _ _ _ _ _ (lin3e38_sz.A_big P U)
    (conj (Z.mul_nonneg_nonneg 100 (Z.of_nat P) ltac:(lia) (Nat2Z.is_nonneg P)) (lin3e38_lvk.p4_lin P ltac:(lia))) (L_A P U) (charge_limits P U)
    B C X Y V) as T.
 cbv zeta in T. rewrite <- third_ff in T.
 assert (D:FF (pc3 P)*FF (pc3 P)>0) by
   (apply Z.lt_gt;apply Z.mul_pos_pos;unfold FF;apply Z.pow_pos_nonneg;lia).
 replace (Z.to_N (token P x g)-2)%N with (Z.to_N (token P x g-2)) by lia.
 unfold mark. replace (2*Z.of_nat (Pnx P)+5) with (2*Z.of_nat (Pnx P)+4+1) by lia.
 exact (range_class _ _ _ D M (child_power P) T).
Qed.
