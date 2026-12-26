From L3 Require lin3e40_l3 lin3e41_fin lin3e437_six lin3e503_direct lin3e514_deficit lin3e525_tick lin3e550_first lin3e552_start lin3e554_actual lin3e554_source lin3e555_age lin3e555_paid lin3e555_price lin3e562_exit lin3e563_land lin3e566_core lin3e566_law lin3e570_block lin3e570_row lin3e570_slots.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick.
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
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e552_start.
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
From L3 Require Import lin3e554_source lin3e503_direct lin3e554_actual.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e555_paid lin3e555_price.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque ageBase.
From L3 Require Import lin3e514_deficit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue ageBase.
From L3 Require Import lin3e562_exit lin3e555_price lin3e554_actual.
Local Open Scope nat_scope.
Local Transparent ageBase.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue ageValue.
From L3 Require Import lin3e563_land lin3e514_deficit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e566_core lin3e566_law lin3e555_age.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e552_start lin3e566_core lin3e570_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e570_slots lin3e570_block lin3e566_law.
Local Open Scope nat_scope.
Lemma second_paid k x u :
 60<=k -> firstPrice k x -> u<x -> rowFund (secondD k) (initialUpper k) u.
Proof.
 intros K X U.
 pose proof (proj2 (second_exact k u K) (proj2 (X u) U)) as B.
 pose proof (proj1 (proj2 (proj1 B) (u/2) (le_n _))) as T.
 pose proof (proj2 (proj2 (proj2 (pass_iff k u (u/2) K (le_n _)) T))) as M.
 unfold rowFund,rowIn,rowList. rewrite scale3_here,offset3_here.
 split.
 - assert (H:exists a, spare a=u mod 2).
   { pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
     destruct (Nat.eq_dec (u mod 2) 0);[exists (Some 0%N)|exists (@None N)];cbn [spare];lia. }
   destruct H as [a H].
   exact (proj1 (proj2 (bill_equiv k u a ltac:(lia) H) B) (k+7) (k+8) 3).
 - change (merge_test (upstairs k) (D03K k) (lastPaid (upstairs k) (ageBase k u) (upperList k u))).
   rewrite (proj1 (upper_paid k u 0 0 0)). exact M.
Qed.
Lemma second_block k x h :
 60<=k -> firstPrice k x -> localDate h+3<x ->
 blockPaid (secondD k) (initialUpper k) h.
Proof.
 intros K X H. split.
 - intros u U. exact (second_paid k x u K X ltac:(lia)).
 - destruct (asking_lands k x (localDate h) K X H
     ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (1+h));lia)) as [w W].
   unfold feeAt,rowPrice. rewrite scale3_here,offset3_here.
   exists (d3K k w w 0). split;[exact (lvg3_T k ltac:(lia))|].
   do 7 (split;[reflexivity|]). exact W.
Qed.
