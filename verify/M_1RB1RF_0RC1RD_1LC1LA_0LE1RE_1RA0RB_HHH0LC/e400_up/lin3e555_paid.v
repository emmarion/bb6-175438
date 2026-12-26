From L3 Require lin3e20_zone lin3e39_inst lin3e40_l3 lin3e503_direct lin3e514_deficit lin3e522_exact lin3e522_tests lin3e522_width lin3e554_aged lin3e554_guard lin3e555_age lin3e555_class lin3e555_ready lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e9_inv lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e40_l3 lin3e514_deficit.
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
From L3 Require Import lin3e522_exact lin3e503_direct lin3e554_guard lin3e522_tests lin3e554_aged lin3e522_width lin3e9_inv.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e555_ready lin3e555_class.
Local Open Scope Z_scope.
Theorem any_age ka t j :
 (60<=ka)%nat -> (j<=2+2*t)%nat ->
 let v:=ageValue ka t j in upperBand ka v ->
 upper_land (upstairs ka) (Z.to_N v) /\ merge_test (upstairs ka) (D03K ka) v.
Proof.
 intros K J v B.
 assert (H:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (le_dec ka (33+16*t)) as [A|A].
 - exact (upper_tests _ (ka+7) (c3h ka) lam3 (kap3K ka) _ _ _ v H
     (lvg3_K ka ltac:(lia)) B (proj2 (history_class ka t j K) A)).
 - set (h:=ageLength ka (2+2*t) j).
   exact (upper_tests _ h (v mod mZ h) lam3 (kap3K ka) _ _ _ v H
     (history_ready ka t j J K ltac:(lia)) B eq_refl).
Qed.
Theorem pass_iff ka u j :
 (60<=ka)%nat -> (j<=u/2)%nat ->
 (upperPass ka u j <-> upperBand ka (upperValue ka u j)).
Proof.
 intros K J. split;[intros [B _];exact B|].
 unfold upperPass. pose proof (Nat.Div0.mul_div_le u 2). rewrite age_at by lia.
 intro B. split;[exact B|exact (any_age ka (u-j) j K ltac:(lia) B)].
Qed.
