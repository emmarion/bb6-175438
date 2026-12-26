From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e451_guard.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma immediate6 : expOK 7842 2 /\ (tokJ 6 7844 2<=14)%Z.
Proof.
 split;[unfold expOK;vm_compute;discriminate|].
 exact (proj1 (no_cross7844 2 (le_n _) ltac:(vm_compute;discriminate))).
Qed.
