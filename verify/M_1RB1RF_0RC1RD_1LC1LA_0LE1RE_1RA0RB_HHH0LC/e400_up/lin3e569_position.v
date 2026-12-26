From L3 Require lin3e39_inst lin3e41_fin lin3e530_ledger lin3e537_cross lin3e550_first lin3e565_tail lin3e566_law lin3e567_age lin3e567_exact lin3e567_order lin3e568_cut.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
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
Local Opaque inputAt.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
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
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e565_tail lin3e566_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lamT kapT.
From L3 Require Import lin3e537_cross lin3e567_age lin3e567_order lin3e567_exact lin3e565_tail lin3e568_cut.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition thirdList k h :=
 ledger (lamT 2) (kapT k 2) (thirdValue k 0) h (h/2).
Lemma third_at k x h j :
 60<=k -> firstPrice k x -> h<thirdLength x ->
 passAt (lamT 2) (kapT k 2) (thirdValue k 0) h j=thirdMarker k h j.
Proof. intros K X H. unfold passAt. rewrite <-(third_iter k x h K X H). reflexivity. Qed.
Lemma all_prior k x y h j :
 60<=k -> firstPrice k x -> firstThird k x y -> h<y -> j<=h/2 ->
 loneAdmission (d4K k 0 0 0) (thirdMarker k h j).
Proof.
 intros K X (B & L & F) H J. pose proof (Nat.Div0.mul_div_le h 2).
 pose proof (proj1 (priced_marker k x h K X ltac:(lia)) (proj2 (F h ltac:(lia)) H)) as U.
 apply (third_admt k x h j K X ltac:(lia) ltac:(lia)).
 split;[exact (third_lower k x h j K X ltac:(lia) ltac:(lia))|].
 exact (Z.le_trans _ _ _ (third_order k x h j h (h/2) K X ltac:(lia) ltac:(lia) ltac:(lia) (le_n _) J) U).
Qed.
