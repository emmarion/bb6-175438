From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e264_step.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint predict (q:nat) ka d f profile A b Q top {struct q} :=
 match q with
 | 0 => top
 | S p => predict p ka d f profile A b (Q+1) (advanceTop ka d f profile A b Q top)
 end.
Local Opaque advanceTop.
Lemma predict_add p q ka d f profile A b Q top :
 predict (p+q) ka d f profile A b Q top =
 predict q ka d f profile A b (Q+p) (predict p ka d f profile A b Q top).
Proof.
 revert Q top. induction p as [|p IH];intros Q top.
 - rewrite Nat.add_0_r. reflexivity.
 - cbn [Nat.add predict]. replace (Q+S p) with (Q+1+p) by lia. apply IH.
Qed.
