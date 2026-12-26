From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma dependent_pair_iff (P U V:Prop) : (P -> (U <-> V)) -> (P /\ U <-> P /\ V).
Proof. intros H. split; intros [A B]; split;[exact A|apply (proj1 (H A));exact B|exact A|apply (proj2 (H A));exact B]. Qed.
