From L3 Require lin3e257_exit lin3e27_geo lin3e39_inst lin3e39_link lin3e40_w4 lin3e41_fin lin3e530_ledger lin3e537_cross lin3e537_test lin3e549_four lin3e550_first lin3e565_tail lin3e566_law lin3e567_class lin3e567_identify lin3e567_tests.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_four.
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
Local Transparent inputAt exitR.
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
From L3 Require Import lin3e39_link lin3e549_four.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e565_tail lin3e40_w4 lin3e566_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lamT kapT.
From L3 Require Import lin3e567_identify lin3e567_tests lin3e567_class lin3e537_test lin3e537_cross.
Local Open Scope Z_scope.
Lemma read_marker l c r u j :
 2<=l -> (j<=u)%nat ->
 passAt l c r u j=Nat.iter j (reG l c) (inputAt l c r (u-j)).
Proof.
 intros L. revert u. induction j as [|j IH];intros u J.
 - rewrite Nat.sub_0_r. change (passAt l c r u 0=inputAt l c r u). unfold passAt,exitR.
   change (Z.of_nat 0%nat) with 0. rewrite !Z.pow_0_r,Z.mul_1_l,Z.div_1_r.
   apply exact_quotient;[lia|]. unfold vL. ring.
 - destruct u as [|u];[lia|].
   rewrite (next_marker l c r L u j ltac:(lia)),IH by lia. reflexivity.
Qed.
Definition thirdMarker k h j := exitR (lamT 2) (kapT k 2) (thirdValue k h) j.
Lemma marker_age k x h j :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 thirdMarker k h j=diagonalAge k (3+2*(h-j)) (1+2*(h-j)) j.
Proof.
 intros K X H J.
 assert (E:forall t,(t<=h)%nat ->
   thirdValue k t=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) t).
 { intros t B. rewrite <-(third_formula k x t K X ltac:(lia)). apply (third_progression k x);try assumption;lia. }
 unfold thirdMarker. rewrite (E h (le_n _)).
 change (passAt (lamT 2) (kapT k 2) (thirdValue k 0) h j=
    diagonalAge k (3+2*(h-j)) (1+2*(h-j)) j).
 rewrite read_marker by (exact third_growth || lia).
 rewrite <-(E (h-j)%nat ltac:(lia)),(third_budget k x (h-j) K X ltac:(lia)). reflexivity.
Qed.
Theorem third_admt k x h j :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h /\ 2*j<=h+2)%nat ->
 let v:=thirdMarker k h j in
 lo4K k<=v<=M4K k -> loneAdmission (d4K k 0 0 0) v.
Proof.
 intros K X H [J M] v B. apply (proj2 (fourth_iff k v K B)).
 unfold v in B |- *. rewrite (marker_age k x h j K X H J) in B |- *.
 apply diagonal_tests;try assumption;lia.
Qed.
