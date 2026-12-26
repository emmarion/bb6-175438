From L3 Require lin3e27_geo lin3e302_test lin3e304_many lin3e39_inst lin3e40_l3 lin3e41_fin lin3e523_paid lin3e530_ledger lin3e549_gate lin3e549_normal lin3e550_gain lin3e554_actual lin3e554_aged lin3e554_guard lin3e554_origin lin3e555_age lin3e555_order lin3e555_paid.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e523_paid lin3e530_ledger.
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
From L3 Require Import lin3e40_l3 lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e523_paid lin3e554_guard lin3e554_origin lin3e554_aged lin3e554_actual.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e555_order lin3e555_paid.
Local Open Scope Z_scope.
Lemma full_upper ka u :
 (60<=ka)%nat ->
 (secondTests ka u <-> upperValue ka u (u/2)<=M3K ka).
Proof.
 intro K. split.
 - intros [[_ H] _]. exact (proj2 (proj1 (H (u/2)%nat (le_n _)))).
 - intro B. pose proof (Nat.Div0.mul_div_le u 2).
   assert (P:forall j, (j<=u/2)%nat -> upperPass ka u j).
   { intros j J. apply (proj2 (pass_iff ka u j K J)).
     exact (within_row ka u u j K ltac:(lia) J B). }
   split;[split|].
   + intros j J. exact (within_row ka u (u-1) j K ltac:(lia) ltac:(lia) B).
   + intros j J. destruct (P j J) as (Y & L & _). exact (conj Y L).
   + intro E. exact (proj2 (proj2 (P (u/2)%nat (le_n _)))).
Qed.
Lemma price_mass ka u :
 (60<=ka)%nat -> vL lam3 (kap3K ka) (ageBase ka u)=regularPrice ka u.
Proof.
 intro K. unfold ageBase,inputAt. rewrite scaled_mass,first_upper,first_weight by exact K.
 reflexivity.
Qed.
Lemma level_threshold ka :
 vL lam3 (kap3K ka) (M3K ka+1)=threshold ka 1.
Proof. rewrite lam3_T,kap3K_T. reflexivity. Qed.
Theorem all_prices ka u j :
 (60<=ka)%nat ->
 (upperValue ka u j<=M3K ka <-> priceTest lam3 (threshold ka 1) (regularPrice ka u) j).
Proof.
 intro K. unfold upperValue,passAt,priceTest.
 rewrite exact_fit by exact (proj1 high_scale).
 rewrite level_threshold,<-price_mass by exact K. reflexivity.
Qed.
Theorem second_exact ka u :
 (60<=ka)%nat -> (secondTests ka u <-> accepts ka u).
Proof.
 intro K. rewrite full_upper by exact K. exact (all_prices ka u _ K).
Qed.
