From L3 Require lin3e467_exit_run.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e459_join lin3e467_plan lin3e467_exit lin3e468_below.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem blank_two6 :
 exists R total, two6 R /\ word_credit R total /\ reaches6 after_frozen (den R 0inf) total.
Proof.
 destruct lin3e467_exit_run.blank_word6 as (R & total & B & W & E).
 exists R,total. exact (conj (last795 R B) (conj W E)).
Qed.
