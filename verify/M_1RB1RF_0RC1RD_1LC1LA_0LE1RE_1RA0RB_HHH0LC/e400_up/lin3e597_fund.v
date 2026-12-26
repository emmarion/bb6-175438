From L3 Require lin3e39_inst lin3e40_w4 lin3e41_fin lin3e437_six lin3e530_ledger lin3e537_cross lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_weight lin3e567_age lin3e569_position lin3e569_scan lin3e570_row lin3e572_step lin3e597_cut lin3e597_mass lin3e597_order lin3e597_permit lin3e597_stream.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e39_inst lin3e550_first lin3e537_cross lin3e41_fin lin3e437_six lin3e554_source lin3e565_seed lin3e566_weight lin3e566_core lin3e565_tail lin3e40_w4 lin3e566_law lin3e567_age lin3e569_scan lin3e569_position lin3e597_order lin3e597_cut lin3e597_mass lin3e570_row lin3e572_step lin3e597_permit lin3e597_stream.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3 kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT kapT.
Lemma at_regular k x h j :
 6<=k -> firstPrice k x -> h<thirdLength x ->
 passAt (lamT 2) (kapT k 2) (thirdValue k 0) h j=thirdMarker k h j.
Proof. intros K X H. unfold passAt. rewrite <-(iter_regular k x h K X H). reflexivity. Qed.
Lemma prior_regular k x y h j :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<y -> j<=h/2 ->
 loneAdmission (d4K k 0 0 0) (thirdMarker k h j).
Proof.
 intros K X (B & L & F) H J. pose proof (Nat.Div0.mul_div_le h 2).
 pose proof (proj1 (priced_regular k x h K X ltac:(lia)) (proj2 (F h ltac:(lia)) H)) as U.
 apply (admt_regular k x h j K X ltac:(lia) ltac:(lia)).
 split;[exact (lower_regular k x h j K X ltac:(lia) ltac:(lia))|].
 exact (Z.le_trans _ _ _ (order_regular k x h j h (h/2) K X ltac:(lia) ltac:(lia) ltac:(lia) (le_n _) J) U).
Qed.
Lemma previous_regular k x y h j :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<=y -> j<h/2 ->
 (lo4K k<=passAt (lamT 2) (kapT k 2) (thirdValue k 0) (h-1) j<=M4K k)%Z.
Proof.
 intros K X Y H J. pose proof (Nat.Div0.mul_div_le h 2).
 pose proof (Nat.div_mod (h-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (h-1) 2 ltac:(lia)).
 pose proof (proj1 (proj2 Y)).
 rewrite (at_regular k x (h-1) j K X ltac:(lia)).
 exact (proj1 (lone_range _ _ (prior_regular k x y (h-1) j K X Y ltac:(lia) ltac:(lia)))).
Qed.
Theorem scan_regular k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<y ->
 fundedScan (d4K k 0 0 0) (thirdValue k h) (thirdList k h).
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as L.
 rewrite (iter_regular k x h K X ltac:(lia)). unfold thirdList.
 apply scan_ledger;[exact third_growth|pose proof (Nat.Div0.mul_div_le h 2);lia| |].
 - intros j J. exact (previous_regular k x y h j K X Y ltac:(lia) J).
 - intros j J. rewrite (at_regular k x h j K X ltac:(lia)).
   exact (prior_regular k x y h j K X Y H J).
Qed.
Theorem scan_iff_regular k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<thirdLength x ->
 (fundedScan (d4K k 0 0 0) (thirdValue k h) (thirdList k h) <-> h<y).
Proof.
 intros K X Y H. split;[|exact (scan_regular k x y h K X Y)].
 intros [B _]. apply (proj1 (proj2 (proj2 Y) h H)).
 apply (proj2 (priced_regular k x h K X H)).
 rewrite (iter_regular k x h K X H) in B. rewrite <-(at_regular k x h (h/2) K X H).
 exact (scan_final (d4K k 0 0 0) (lamT 2) (kapT k 2) (thirdValue k 0) h (h/2)
   third_growth ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia) B).
Qed.
Lemma start_regular k x :
 6<=k -> firstPrice k x -> nextBase (secondD k) (initialUpper k)=thirdValue k 0.
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x K X))).
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 assert (J:0<thirdLength x) by lia.
 rewrite <-(formula_regular k x 0 K X J),real_send.
 exact (eq_sym (start_payment _ _ (ready_regular k x 0 K X J))).
Qed.
Theorem fund_regular k x y u :
 6<=k -> firstPrice k x -> thirdLimit k x y -> u<thirdLength x ->
 (rowFund (d4K k 0 0 0) (thirdValue k 0) u <-> u<y).
Proof.
 intros K X Y U. pose proof (scan_iff_regular k x y u K X Y U) as H.
 rewrite (iter_regular k x u K X U) in H. exact H.
Qed.
