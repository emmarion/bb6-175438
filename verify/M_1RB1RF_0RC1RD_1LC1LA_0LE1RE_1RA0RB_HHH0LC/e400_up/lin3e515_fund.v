From L3 Require lin3e223_place lin3e230_cost lin3e237_value lin3e257_budget lin3e257_div lin3e274_return lin3e288_reserve lin3e38_fin lin3e38_sz lin3e39_sz lin3e42_fast lin3e504_band lin3e505_pay lin3e505_step lin3e507_seq lin3e508_dist lin3e511_scale lin3e512_range lin3e512_turn lin3e513_gap lin3e515_hit lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_band lin3e223_place lin3e38_fin lin3e257_div lin3e257_budget lin3e230_cost lin3e237_value lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_step lin3e505_pay lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale lin3e507_seq lin3e512_range lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged fee token.
From L3 Require Import lin3e512_turn lin3e42_fast lin3e508_dist lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged payout fee token thirdGap bill.
From L3 Require Import lin3e513_gap lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due payout fee.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e237_value lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP payout fee lin3e227_relay.balanceAt bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP payout fee lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque payout fee token thirdGap bill.
From L3 Require Import lin3e93_sweep.
Local Transparent upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged fee token payout thirdGap bill.
From L3 Require Import lin3e288_reserve lin3e274_return lin3e38_sz lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged payout fee token bill thirdGap lin3e504_hist.due.
From L3 Require Import lin3e515_hit lin3e39_sz lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent bill.
Lemma pays_later P x g y f : RegA P -> 0<=x ->
 price3 P y f+15*8192*p4 (P+P)<=price3 P x g ->
 bill P y f/15+2+4097*p4 (P+P)<=token P x g.
Proof.
 intros R H D. pose proof (yield_floor P x g R H).
 pose proof (proj1 (exact_fees P x g)).
 pose proof (proj2 (exact_fees P y f)).
 destruct R as (C & _ & U).
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C U).
 assert (F:final3 P=4) by exact (uEcQ_R P C U).
 pose proof (lin3e38_sz.n_A P C). pose proof (lin3e38_sz.A_big P C).
 pose proof (quad_le P (P+P) ltac:(lia)) as Q. rewrite p4_eq in Q at 1.
 unfold bill in *. lia.
Qed.
Local Opaque bill.
Lemma refund_balance ka d : (spanT d<=ka)%nat ->
 Z.of_N (refund ka d)=token (upperP ka) (payout ka d) (fee ka d)-2.
Proof.
 intro H. pose proof (proj1 (payout_reserve ka d H)). unfold refund. lia.
Qed.
Lemma phase_cost ka d : (60<=ka)%nat -> (spanT (S (S d))<=ka)%nat ->
 cost ka (S (S d))+4097*p4 (upperP ka+upperP ka)<=Z.of_N (refund ka d).
Proof.
 intros K H. assert (J:(spanT (S d)<=ka)%nat) by (unfold spanT in *;lia).
 rewrite refund_balance by (unfold spanT in *;lia).
 pose proof (hit_rises ka d K J) as A.
 pose proof (hit_rises ka (S d) K H) as B.
 assert (R:RegA (upperP ka)) by exact (regA_PL ka 1 ltac:(lia)).
 assert (W:0<=payout ka d).
 { rewrite payout_age by lia.
   unfold spanT in H.
   pose proof (proj1 (aged_band ka (S d) (S (S d)) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia. }
 pose proof (lin3e38_sz.A_big _ (proj1 R)).
 assert (D:hit ka d+120*4^Z.of_nat (upperP ka)<=hit ka (S (S d))) by lia.
 unfold hit in D.
 pose proof (pays_later _ _ _ _ _ R W (price_drop _ _ _ _ _ R D)).
 unfold cost. lia.
Qed.
Definition remainder ka d :=
 let e:=S (S d) in thirdGap (upperP ka) (far ka e (refund ka d))-cost ka e.
Lemma far_save ka d G :
 far ka d G=save (upperP ka) G (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [far lastRow lin3e505_step.advance startRow localNext snd save hold exitPay].
 reflexivity.
Qed.
