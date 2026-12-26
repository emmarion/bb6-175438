From L3 Require lin3e20_zone lin3e39_inst lin3e40_l3 lin3e41_fin lin3e503_direct lin3e514_deficit lin3e525_tick lin3e530_ledger lin3e552_start lin3e554_guard lin3e554_source.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e552_start.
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
From L3 Require Import lin3e554_source lin3e503_direct lin3e554_guard.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition secondBill ka r rs (a:option N) :=
 (forall i j k,budgeted (d3K ka i j k) r rs) /\
 match a with
 | Some _ => merge_test (upstairs ka) (D03K ka) (lastPaid (upstairs ka) r rs)
 | None => True end.
Definition secondTests ka u := upperTests ka u /\ (u mod 2=0 -> mergeUpper ka u).
Lemma bill_equiv ka u a :
 6<=ka -> spare a=u mod 2 ->
 (secondBill ka (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u) a <->
 secondTests ka u).
Proof.
 intros K E. assert (P:4<=upstairs ka) by (unfold upstairs,Pnx;lia).
 unfold secondBill,secondTests.
 rewrite <-scan_tests,<-test_equiv by exact P. rewrite <-upper_merge_test.
 split.
 - intros [H B]. split;[exact (proj2 (proj2 (H 0 0 0)))|].
   intro M. destruct a;[exact B|cbn [spare] in E;lia].
 - intros [H B]. split.
   + intros i j k. exact (conj (lvg3_T ka ltac:(lia)) (conj P H)).
   + destruct a;[apply B;exact (eq_sym E)|exact I].
Qed.
