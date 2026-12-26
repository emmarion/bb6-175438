From L3 Require lin3e223_place lin3e227_upper lin3e229_hit lin3e229_test lin3e230_cost lin3e237_cycle lin3e237_value lin3e257_div lin3e288_reserve lin3e297_threshold lin3e34_tr lin3e39_link lin3e42_fast lin3e505_pay lin3e507_seq lin3e508_dist lin3e511_scale lin3e512_range lin3e512_turn lin3e513_gap lin3e514_place lin3e515_fund lin3e516_origin lin3e9_inv lin3e9_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e223_place lin3e227_upper lin3e257_div lin3e229_hit lin3e230_cost lin3e237_value.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_pay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale lin3e507_seq lin3e512_range.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged fee token.
From L3 Require Import lin3e512_turn lin3e42_fast lin3e508_dist lin3e511_scale.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged payout fee token thirdGap bill.
From L3 Require Import lin3e513_gap.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due payout fee.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e237_value.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP payout fee lin3e227_relay.balanceAt bill.
Local Open Scope nat_scope.
Local Opaque upperP payout fee lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque payout fee token thirdGap bill.
From L3 Require Import lin3e514_place.
Local Transparent upperP.
From L3 Require Import lin3e297_threshold.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged fee token payout thirdGap bill.
From L3 Require Import lin3e288_reserve.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged payout fee token bill thirdGap lin3e504_hist.due.
From L3 Require Import lin3e515_fund lin3e229_test lin3e39_link lin3e237_cycle.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due upperP.
From L3 Require Import lin3e516_origin.
Local Open Scope Z_scope.
Local Opaque KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Transparent fee.
Lemma real_fee ka d : (spanT d<=ka)%nat ->
 Z.of_N (fee ka d)=hitCost (upperP ka) (exitPay ka (2*d+1) (S d)) (exitPay ka (2*d+2) (S d)).
Proof.
 unfold spanT. intro K. unfold fee. apply priced_gap;[lia|apply exit_positive;lia|apply exit_positive;lia].
Qed.
Local Opaque fee.
Lemma save_exact P G a b :
 RegA P -> rich P G -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N (save P G a b)=Z.of_N G-8+4*a-KR P-tollL P-MRof P b.
Proof.
 intros R H A B U.
 pose proof (cost_merge _ _ R U) as L.
 pose proof (lin3e297_threshold.merge_floor P b R B) as V.
 pose proof (quad_pos (P+P)) as T. rewrite quad_plus in T,V.
 unfold rich in H. unfold save,hold,gz,MRof in *. cbv zeta.
 rewrite !Z2N.id by lia. lia.
Qed.
Lemma refund_rich ka d : (60<=ka)%nat -> (spanT (S (S d))<=ka)%nat ->
 rich (upperP ka) (refund ka d).
Proof.
 intros K H. pose proof (phase_cost ka d K H).
 pose proof (proj1 (debit_limit ka (S (S d)) H)).
 pose proof (quad_pos (upperP ka+upperP ka)). unfold rich. rewrite <-quad_plus. lia.
Qed.
Lemma refund_formula ka d : (1<=d)%nat -> (spanT d<=ka)%nat ->
 15*Z.of_N (refund ka d)=give3 ka (anchor ka d)+60.
Proof.
 intros D H. rewrite refund_balance by exact H.
 pose proof (proj1 (exact_fees (upperP ka) (payout ka d) (fee ka d))) as F.
 destruct (anchor_rows ka d ltac:(unfold spanT in H;lia) D) as (_ & B & C & X & _).
 unfold yield3,price3 in F. rewrite X. rewrite (real_fee ka d H),B,C,X in F.
 unfold give3,EXG,Psi15G,g3G,hitCost in *. cbv zeta.
 match type of F with ?a = ?b => match goal with |- ?c = ?d => replace c with (a+60) by ring end end. rewrite F. ring.
Qed.
Local Transparent thirdGap bill.
Lemma gap_formula ka d G :
 (1<=d)%nat -> (spanT d<=ka)%nat -> rich (upperP ka) G ->
 15*(thirdGap (upperP ka) (far ka d G)-cost ka d)=
 15*Z.of_N G+cost3 ka (anchor ka d).
Proof.
 intros D H R. rewrite far_save.
 pose proof (proj2 (exact_fees (upperP ka) (payout ka d) (fee ka d))) as F.
 fold (cost ka d) in F.
 assert (K:(20+8*d<=ka)%nat) by exact H.
 destruct (anchor_rows ka d ltac:(lia) D) as (A & B & C & X & _).
 assert (Y:=save_exact (upperP ka) G (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d))
   (regA_PL ka 1 ltac:(lia)) R (exit_positive ka (2*d) d ltac:(lia) ltac:(lia) ltac:(lia))
   (exit_positive ka (2*d+1) (S d) ltac:(lia) ltac:(lia) ltac:(lia))
   (proj2 (draw_band ka (2*d+1) (S d) ltac:(lia) ltac:(lia) ltac:(lia)))).
 unfold thirdGap. rewrite Y,A,B. unfold bill at 1 in F.
 unfold price3 in F. rewrite (real_fee ka d H),B,C,X in F.
 unfold cost3,phiG,gfG,EBG,Psi15G,g3G,hitCost,MRof,pc3 in *. cbv zeta.
 rewrite Z.mul_sub_distr_l,F. ring.
Qed.
