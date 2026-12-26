From L3 Require lin3e108_l1s lin3e206_single lin3e259_block lin3e326_suffix lin3e327_plan lin3e330_generate lin3e94_trunc lin3e96_ind.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e259_block.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e94_trunc lin3e108_l1s lin3e326_suffix lin3e327_plan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque currentR lin3e137_cnt.cntA lin3e257_gate.outR.
Local Opaque five_plan trlN lin3e137_cnt.cntA.
From L3 Require Import lin3e330_generate lin3e206_single lin3e96_ind.
Local Open Scope nat_scope.
Definition h5 := indexAt 8 (196+5+2).
Definition f5 := waitingAt 8 (196+5+2).
Definition g5 := trlG 5 (start_gap 5 h5 f5) five_plan.
Definition runs5 w R := generated 5 h5 f5 1739 433 five_plan w R.
Lemma retain_single m b t g R c :
 Nat.even m=true -> 1<=t ->
 TrS (S m+2) (nnL m) t g [] R (last_left (S m+2) (nnL m) (Lres m b)) c ->
 single m b t g [] R c.
Proof. intros E B. unfold nnL,Lres. rewrite E. exact (fun H => conj B H). Qed.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt Lres last_left.
Local Opaque nnL start_gap generated trlG TrS.
