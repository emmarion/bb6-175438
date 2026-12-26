From L3 Require lin3e469_join_run.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e459_join lin3e465_sweep lin3e468_exit lin3e469_plan lin3e469_exit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem blank_last6 :
 exists rest total, last_credit rest total /\ reaches6 after_last (den rest 0inf) total.
Proof.
 destruct blank_two6 as (base & z & T & W & Run).
 destruct (lin3e469_join_run.pass_two _ T) as (rest & Rec).
 destruct (apply_section _ _ _ _ _ _ last_test6 last_free6 (get_two _ _ Rec) Run)
   as (its & D & F & E).
 exists rest. eexists. split;[|exact E]. exists base,z,its.
 exact (conj Rec (conj W (conj D (conj F eq_refl)))).
Qed.
