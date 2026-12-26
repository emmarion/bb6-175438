From L3 Require lin3e223_place lin3e224_cross lin3e229_hit lin3e38_fin lin3e38_sz lin3e513_tight lin3e93_sweep lin3h15_base lin3h15_e504_band lin3h16_base lin3h16_e507_bill lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_range lin3h16_e513_gap.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e38_fin lin3e229_hit lin3e93_sweep.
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
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e224_cross lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due lin3e512_range.payout lin3e507_seq.fee.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep lin3e513_tight lin3h15_base lin3h15_e504_band lin3h16_base lin3h16_e507_bill lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_range lin3h16_e513_gap.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque fee.
Local Opaque payout fee.
Local Opaque lin3h15_e504_hist.due payout fee.
Section Line.
Context {LINE_ : Line}.
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation fee_hit := (@lin3h16_e507_seq.fee_hit LINE_).
Local Notation payout_range := (@lin3h16_e512_range.payout_range LINE_).
Local Notation draw_band := (@lin3h16_e513_gap.draw_band LINE_).
Lemma tight_payout ka d : spanW ka d ->
 let x:=payout ka d in let Y:=hitValue (upperP ka) x (Z.of_N (fee ka d)) in
 0<=Y /\ 4*Y<=p4 (qHigh ka).
Proof.
 intro K. pose proof (proj1 (payout_range ka d K)) as H. unfold spanW,spanT in K.
 cbv zeta. rewrite fee_hit by lia. split;[exact H|].
 unfold realHit,qHigh. apply tight_hit;[apply regP2;lia| | |].
 - pose proof (proj1 (aged_band ka d (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - exact (proj2 (draw_band ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.
End Line.
