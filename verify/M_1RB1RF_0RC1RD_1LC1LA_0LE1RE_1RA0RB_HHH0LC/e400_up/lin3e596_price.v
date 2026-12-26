From L3 Require lin3e27_geo lin3e302_test lin3e304_many lin3e39_inst lin3e40_l3 lin3e530_ledger lin3e549_gate lin3e549_normal lin3e550_gain lin3e554_actual lin3e554_aged lin3e554_guard lin3e554_source lin3e555_age lin3e555_order lin3e555_price lin3e595_mass lin3e596_base lin3e596_marker.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e302_test lin3e549_gate lin3e304_many lin3e549_normal lin3e550_gain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e40_l3.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e551_call.onCall.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e554_source lin3e554_guard lin3e554_aged lin3e554_actual.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e555_order lin3e555_price lin3e596_base lin3e596_marker lin3e595_mass.
Local Open Scope Z_scope.
Lemma first_band ka :
 (6<=ka)%nat -> lo3K ka<=initialUpper ka /\ 0<=vL lam3 (kap3K ka) (initialUpper ka).
Proof. intro K. destruct (initial_band ka K) as [[A _] B]. exact (conj A B). Qed.
Theorem regular_order ka u j v k :
 (6<=ka)%nat -> (j<=u)%nat -> (k<=v)%nat -> (u<=v)%nat -> (j<=k)%nat ->
 upperValue ka u j<=upperValue ka v k.
Proof.
 intros K J B U I. pose proof (proj1 high_scale) as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (first_band ka K))
    (gain_order lam3 u j v k L J B U I)) as E.
 rewrite <-!measured_value in E by assumption. unfold vL in E.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (lam3-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Theorem regular_within ka u v j :
 (6<=ka)%nat -> (j<=v<=u)%nat -> (j<=u/2)%nat ->
 upperValue ka u (u/2)<=M3K ka -> upperBand ka (upperValue ka v j).
Proof.
 intros K B I H. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (regular_order ka 0 0 v j K (le_n _) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
   rewrite age_at in A by lia. exact (Z.le_trans _ _ _ (proj1 (first_band ka K)) A).
 - exact (Z.le_trans _ _ _ (regular_order ka v j u (u/2) K ltac:(lia) ltac:(lia) ltac:(lia) I) H).
Qed.
Lemma regular_upper ka u :
 (6<=ka)%nat ->
 (secondTests ka u <-> upperValue ka u (u/2)<=M3K ka).
Proof.
 intro K. split.
 - intros [[_ H] _]. exact (proj2 (proj1 (H (u/2)%nat (le_n _)))).
 - intro B. pose proof (Nat.Div0.mul_div_le u 2).
   assert (P:forall j, (j<=u/2)%nat -> upperPass ka u j).
   { intros j J. apply (proj2 (marker_iff ka u j K J)).
     exact (regular_within ka u u j K ltac:(lia) J B). }
   split;[split|].
   + intros j J. exact (regular_within ka u (u-1) j K ltac:(lia) ltac:(lia) B).
   + intros j J. destruct (P j J) as (Y & L & _). exact (conj Y L).
   + intro E. exact (proj2 (proj2 (P (u/2)%nat (le_n _)))).
Qed.
Theorem regular_prices ka u j :
 (6<=ka)%nat ->
 (upperValue ka u j<=M3K ka <-> priceTest lam3 (threshold ka 1) (regularPrice ka u) j).
Proof.
 intro K. unfold upperValue,passAt,priceTest.
 rewrite exact_fit by exact (proj1 high_scale).
 rewrite level_threshold,<-regular_mass by exact K. reflexivity.
Qed.
Theorem regular_second ka u :
 (6<=ka)%nat -> (secondTests ka u <-> accepts ka u).
Proof.
 intro K. rewrite regular_upper by exact K. exact (regular_prices ka u _ K).
Qed.
