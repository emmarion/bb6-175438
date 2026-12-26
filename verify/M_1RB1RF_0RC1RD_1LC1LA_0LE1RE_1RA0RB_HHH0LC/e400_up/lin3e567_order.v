From L3 Require lin3e257_exit lin3e27_geo lin3e39_inst lin3e523_paid lin3e524_update lin3e530_ledger lin3e550_first lin3e555_order lin3e565_tail lin3e566_law lin3e567_age lin3e567_base.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit lin3e523_paid lin3e524_update lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e523_paid.
Local Open Scope Z_scope.
Local Transparent inputAt exitR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e555_order.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
From L3 Require Import lin3e555_order.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e565_tail lin3e566_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lamT kapT.
From L3 Require Import lin3e567_base lin3e567_age lin3e524_update lin3e523_paid lin3e555_order.
Local Open Scope Z_scope.
Lemma third_iter k x h :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdValue k h=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) h.
Proof.
 intros K X H. rewrite <-(third_formula k x h K X H). exact (third_progression k x h K X H).
Qed.
Lemma third_gain k x h j :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 vL (lamT 2) (kapT k 2) (thirdMarker k h j)=gainAt (lamT 2) h j*vL (lamT 2) (kapT k 2) (thirdValue k 0).
Proof.
 intros K X H J. unfold thirdMarker. rewrite (third_iter k x h K X H).
 unfold inputAt,gainAt. rewrite exit_mass,scaled_mass by (exact third_growth || lia). ring.
Qed.
Lemma marker_zero l c r : 2<=l -> exitR l c r 0=r.
Proof.
 intro L. unfold exitR. change (Z.of_nat 0%nat) with 0. rewrite !Z.pow_0_r,Z.mul_1_l,Z.div_1_r.
 apply exact_quotient;[lia|]. unfold vL. ring.
Qed.
Lemma third_order k x u j v m :
 (60<=k)%nat -> firstPrice k x -> (v<thirdLength x)%nat ->
 (j<=u)%nat -> (m<=v)%nat -> (u<=v)%nat -> (j<=m)%nat ->
 thirdMarker k u j<=thirdMarker k v m.
Proof.
 intros K X H J B U I. pose proof third_growth as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (third_initial_band k x K X))
    (gain_order (lamT 2) u j v m L J B U I)) as E.
 rewrite <-(third_gain k x u j K X ltac:(lia) J),<-(third_gain k x v m K X H B) in E.
 unfold vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (lamT 2-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
