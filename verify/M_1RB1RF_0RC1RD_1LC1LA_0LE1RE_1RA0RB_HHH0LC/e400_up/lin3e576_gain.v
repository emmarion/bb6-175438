From L3 Require lin3e27_geo lin3e39_inst lin3e523_paid lin3e530_ledger lin3e550_first lin3e555_order lin3e565_tail lin3e566_law lin3e567_age lin3e567_base lin3e567_order.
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
Local Transparent inputAt lin3e257_exit.exitR.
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
From L3 Require Import lin3e567_base lin3e567_age lin3e523_paid lin3e555_order lin3e567_order lin3e565_tail.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e566_law lin3e39_inst.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lamT kapT lam3 kap3K.
Lemma unused_gain l h j :
 3<=l -> (j<=h)%nat -> gainAt l h j<=l^Z.of_nat (h+j).
Proof.
 intros L J. unfold gainAt.
 replace (Z.of_nat (h+j)) with (2*Z.of_nat j+Z.of_nat (h-j)) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 apply Z.pow_le_mono_l. unfold muL. rewrite Z.pow_2_r. nia.
Qed.
Lemma early_marker k x h j :
 (60<=k)%nat -> firstPrice k x -> (j<=h)%nat -> (h+j<thirdLength x)%nat ->
 thirdMarker k h j<=thirdValue k (h+j).
Proof.
 intros K X J H. pose proof third_growth as L.
 assert (M:3<=lamT 2) by (vm_compute;discriminate).
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (third_initial_band k x K X))
   (unused_gain _ h j M J)) as E.
 rewrite <-(third_gain k x h j K X ltac:(lia) J),<-scaled_mass in E.
 fold (inputAt (lamT 2) (kapT k 2) (thirdValue k 0) (h+j)) in E.
 rewrite <-(third_iter k x (h+j) K X H) in E.
 unfold vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (lamT 2-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
