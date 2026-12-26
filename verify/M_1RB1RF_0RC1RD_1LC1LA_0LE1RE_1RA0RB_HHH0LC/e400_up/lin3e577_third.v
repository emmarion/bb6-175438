From L3 Require lin3e42_fast lin3e437_six lin3e550_first lin3e554_source lin3e564_request lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e567_exact lin3e568_cut lin3e572_step lin3e573_guard lin3e573_order lin3e573_third lin3e574_hit lin3e575_land lin3e576_permit lin3e577_depth lin3e577_embed.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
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
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e437_six.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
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
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e564_request.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e565_seed.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e566_core lin3e565_tail lin3e566_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e567_exact lin3e565_tail lin3e568_cut lin3e566_core.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e566_law lin3e572_step lin3e573_order lin3e573_third lin3e573_guard lin3e574_hit lin3e575_land.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e568_cut lin3e567_exact lin3e576_permit lin3e577_depth lin3e577_embed.
Local Open Scope nat_scope.
Definition thirdWide k x i m :=
 wideGuard (highD k) (nextBase (secondD k) (initialUpper k)) i (thirdLength x) m (riseHeight k).
Theorem third_wide_guard k x y i m :
 60<=k -> firstPrice k x -> firstThird k x y ->
 (thirdWide k x i m <-> nextHeight k+3<=i /\ thirdDate m<=y).
Proof.
 intros K X Y. unfold thirdWide. rewrite (actual_third k x K X). split.
 - intros (_ & _ & _ & A & F & G & _ & Cap). split;[exact Cap|].
   apply Nat.le_ngt. intro U.
   pose proof (wide_funded (highD k) (thirdValue k 0) m (conj A (conj F G)) y
     ltac:(unfold thirdDate,maxAge in *;lia)) as B.
   exact (Nat.lt_irrefl y (proj1 (actual_fund k x y y K X Y (le_n _)) B)).
 - intros [Cap H].
   split;[exact (regA_PL k 3 ltac:(lia))|]. split;[exact (proj1 (third_spacing k K))|].
   split;[exact (third_spare k)|]. split;[exact (admtted_start k K)|].
   split;[exact (combined_third k x y K X Y)|].
   split;[|exact (conj (Nat.le_trans _ _ _ H (Nat.lt_le_incl _ _ (proj1 (proj2 Y)))) Cap)].
   intros l L. assert (U:localDate l+3<y) by (unfold thirdDate,localDate in *;lia).
   split.
   + intros u B. exact (proj2 (actual_fund k x y u K X Y ltac:(lia)) ltac:(lia)).
   + assert (M:localDate l mod 4=1).
     { symmetry. apply (Nat.mod_unique _ _ (1+l));unfold localDate;lia. }
     destruct (third_landing k x y (localDate l) K X Y U M) as [w W].
     exact (allow_four k w _ _ K W).
Qed.
