From L3 Require lin3e39_inst lin3e40_w4 lin3e41_fin lin3e530_ledger lin3e537_cross lin3e550_first lin3e565_tail lin3e566_law lin3e567_order lin3e568_cut lin3e569_position lin3e569_scan.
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
From L3 Require Import lin3e565_tail lin3e40_w4 lin3e566_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lamT kapT.
From L3 Require Import lin3e537_cross lin3e567_order lin3e565_tail lin3e568_cut lin3e569_scan lin3e569_position.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma old_band k x y h j :
 60<=k -> firstPrice k x -> firstThird k x y -> h<=y -> j<h/2 ->
 (lo4K k<=passAt (lamT 2) (kapT k 2) (thirdValue k 0) (h-1) j<=M4K k)%Z.
Proof.
 intros K X Y H J. pose proof (Nat.Div0.mul_div_le h 2).
 pose proof (Nat.div_mod (h-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (h-1) 2 ltac:(lia)).
 pose proof (proj1 (proj2 Y)).
 rewrite (third_at k x (h-1) j K X ltac:(lia)).
 exact (proj1 (lone_range _ _ (all_prior k x y (h-1) j K X Y ltac:(lia) ltac:(lia)))).
Qed.
Theorem prior_scan k x y h :
 60<=k -> firstPrice k x -> firstThird k x y -> h<y ->
 fundedScan (d4K k 0 0 0) (thirdValue k h) (thirdList k h).
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as L.
 rewrite (third_iter k x h K X ltac:(lia)). unfold thirdList.
 apply scan_ledger;[exact third_growth|pose proof (Nat.Div0.mul_div_le h 2);lia| |].
 - intros j J. exact (old_band k x y h j K X Y ltac:(lia) J).
 - intros j J. rewrite (third_at k x h j K X ltac:(lia)).
   exact (all_prior k x y h j K X Y H J).
Qed.
Theorem third_scan k x y h :
 60<=k -> firstPrice k x -> firstThird k x y -> h<thirdLength x ->
 (fundedScan (d4K k 0 0 0) (thirdValue k h) (thirdList k h) <-> h<y).
Proof.
 intros K X Y H. split;[|exact (prior_scan k x y h K X Y)].
 intros [B _]. apply (proj1 (proj2 (proj2 Y) h H)).
 apply (proj2 (priced_marker k x h K X H)).
 rewrite (third_iter k x h K X H) in B. rewrite <-(third_at k x h (h/2) K X H).
 exact (scan_final (d4K k 0 0 0) (lamT 2) (kapT k 2) (thirdValue k 0) h (h/2)
   third_growth ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia) B).
Qed.
