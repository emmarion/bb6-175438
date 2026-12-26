From L3 Require lin3e304_many lin3e39_inst lin3e40_w4 lin3e41_fin lin3e537_cross lin3e549_gate lin3e550_first lin3e565_seed lin3e565_tail lin3e566_law lin3e567_age lin3e567_base lin3e567_order.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_gate lin3e304_many.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e537_cross lin3e41_fin.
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
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
From L3 Require Import lin3e537_cross.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e565_seed.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e565_tail lin3e549_gate lin3e304_many lin3e40_w4 lin3e566_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lamT kapT.
From L3 Require Import lin3e537_cross lin3e567_base lin3e567_age lin3e567_order.
Local Open Scope Z_scope.
Definition fitsThird k h j :=
 priceTest (lamT 2) (threshold k 2) (thirdPrice k h) j.
Lemma third_lower k x h j :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 lo4K k<=thirdMarker k h j.
Proof.
 intros K X H J. pose proof (third_order k x 0 0 h j K X H ltac:(lia) J ltac:(lia) ltac:(lia)) as E.
 unfold thirdMarker at 1 in E. rewrite marker_zero in E by exact third_growth.
 exact (Z.le_trans _ _ _ (proj1 (proj1 (third_initial_band k x K X))) E).
Qed.
Theorem admtted_start k : (60<=k)%nat -> loneAdmission (d4K k 0 0 0) (thirdValue k 0).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (third_tail x ltac:(lia)) as T.
 pose proof (third_admt k x 0 0 K X ltac:(unfold thirdDate in T;lia) ltac:(lia)) as V.
 unfold thirdMarker in V. rewrite marker_zero in V by exact third_growth.
 exact (V (proj1 (third_initial_band k x K X))).
Qed.
