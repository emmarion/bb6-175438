From L3 Require lin3e16_child lin3e223_place lin3e229_hit lin3e237_value lin3e38_fin lin3e38_sz lin3e42_fast lin3e504_band lin3e507_bill lin3e507_seq lin3e508_dist lin3e511_scale lin3e512_range lin3e515_grow lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_child.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_band lin3e223_place lin3e38_fin lin3e229_hit lin3e237_value lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale lin3e507_seq lin3e512_range lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged fee lin3e257_div.token.
From L3 Require Import lin3e42_fast lin3e508_dist lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged payout fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e507_bill lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due payout fee.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e237_value lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP payout fee lin3e227_relay.balanceAt lin3e257_div.bill.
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
Local Opaque payout fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Transparent upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged fee lin3e257_div.token payout lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e38_sz lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged payout fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
From L3 Require Import lin3e515_grow lin3e93_sweep.
Local Open Scope Z_scope.
Definition hit ka d := hitValue (upperP ka) (payout ka d) (Z.of_N (fee ka d)).
Lemma hit_increment P a b c u v w :
 0<=a -> 0<=b -> 4*u<=4^Z.of_nat P -> 4*v<=4^Z.of_nat P ->
 c-a<w-u -> hitY P a b c+120*4^Z.of_nat P<=hitY P u v w.
Proof.
 intros B C U V I.
 assert (H:0<4^Z.of_nat P) by (apply Z.pow_pos_nonneg;lia).
 unfold hitY. nia.
Qed.
Lemma hit_rises ka d : (60<=ka)%nat -> (spanT (S d)<=ka)%nat ->
 hit ka d+120*4^Z.of_nat (upperP ka)<=hit ka (S d).
Proof.
 unfold spanT. intros K H. unfold hit.
 rewrite !fee_hit by lia. rewrite !payout_age by lia. unfold realHit.
 apply hit_increment.
 - pose proof (proj1 (aged_band ka d (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (proj2 (aged_band ka (S d) (S (S d)) ltac:(lia) ltac:(lia)))).
   unfold D02K in *. lia.
 - pose proof (proj1 (proj2 (aged_band ka (S (S d)) (S (S d)) ltac:(lia) ltac:(lia)))).
   unfold D02K in *. lia.
 - exact (payment_accelerates ka d K).
Qed.
Lemma price_drop P x g y f : RegA P ->
 hitValue P x (Z.of_N g)+120*4^Z.of_nat P<=hitValue P y (Z.of_N f) ->
 price3 P y f+15*8192*p4 (P+P)<=price3 P x g.
Proof.
 intros R H.
 pose proof (lin3e38_sz.A_big P (proj1 R)) as A.
 assert (E:FF (pc3 P)=1024*p4 (P+P)).
 { unfold FF,pc3. replace (2*P+3+2)%nat with (5+(P+P))%nat by lia.
   rewrite <-p4_eq,quad_plus. reflexivity. }
 pose proof (quad_pos (P+P)).
 unfold hitValue in H. unfold price3. rewrite E. nia.
Qed.
