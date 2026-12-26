From L3 Require lin3e273_local lin3e273_merge lin3e41_fin lin3e42_fast lin3e550_first lin3e566_law lin3e567_base lin3e568_cut lin3e570_slots lin3e573_land lin3e573_third lin3e574_hit lin3e575_ages lin3e575_fit lin3e575_gate lin3e93_sweep.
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
From L3 Require Import lin3e273_local lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e41_fin lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e273_merge lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
From L3 Require Import lin3e273_merge lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e566_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e567_base lin3e568_cut lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e570_slots lin3e566_law lin3e573_land lin3e573_third lin3e574_hit lin3e575_gate lin3e575_fit lin3e575_ages lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition highFee k := feeAt (highD k) (thirdValue k 0).
Lemma high_bounds k x y h :
 60<=k -> firstPrice k x -> firstThird k x y -> h+3<y ->
 (0<=highHit k h /\ 4*highHit k h<=p4 (size4 k))%Z.
Proof.
 intros K X Y H.
 exact (row_hit (highD k) (thirdValue k 0) h (regA_PL k 3 ltac:(lia))
   (proj2 (third_initial_band k x K X)) (fun u U=>proj2 (actual_fund k x y u K X Y ltac:(lia)) ltac:(lia))).
Qed.
Theorem high_frozen k x y h :
 60<=k -> firstPrice k x -> firstThird k x y -> h+3<y -> h mod 4=1 ->
 acceptsFrozen (size4 k) (highHit k h).
Proof.
 intros K X Y H U. pose proof (proj1 (proj2 Y)) as L.
 pose proof (proj1 (high_bounds k x y h K X Y H)) as G.
 rewrite (high_closed k x y h K X Y H) in G |- *.
 destruct (shared_age k x h K X ltac:(lia) U) as (a & b & j & J & A & B).
 rewrite A,B in G |- *. exact (frozen_history k a b j (highPrice k (h+3)) K J G).
Qed.
Theorem third_landing k x y h :
 60<=k -> firstPrice k x -> firstThird k x y -> h+3<y -> h mod 4=1 ->
 exists w, lin3e273_local.landing (d4K k w w 0) (highPrice k (h+3)) (highFee k h).
Proof.
 intros K X Y H U.
 destruct (high_bounds k x y h K X Y H) as [A B].
 destruct (high_frozen k x y h K X Y H U) as [w W].
 exists w. split;[exact A|]. split.
 - change (2*highHit k h<=5*4^Z.of_nat (size4 k))%Z. rewrite p4_eq in B. lia.
 - unfold gate. apply Bool.orb_true_iff. right. exact W.
Qed.
