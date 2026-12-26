From L3 Require lin3e465_exit_run.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e459_join lin3e130_cy lin3e465_sweep lin3e466_split lin3e466_plan lin3e467_record lin3e467_plan lin3e467_exit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem blank_word6 :
 exists R total, below795 R /\ word_credit R total /\ reaches6 after_frozen (den R 0inf) total.
Proof.
 destruct lin3e465_exit_run.blank_high6 as (T & z & Origin & Credit & Run).
 destruct (frozen795 T Origin) as (gf & R & Below & Band & A).
 destruct (apply_section _ _ _ _ _ _ test_marks marks_free (read_cap _ _ _ _ _ A) Run)
   as (ms & D & M & E).
 destruct (apply_section _ _ _ _ _ _ frozen_test frozen_free (frozen_section _ _ R Band) E)
   as (its & Eq & F & End).
 exists R. eexists. split;[exact Below|]. split;[|exact End].
 exists gf,(z+Z.of_nat (ilen ms))%Z,its. split;[|exact (conj Band (conj Eq (conj F eq_refl)))].
 exists T,z,ms. exact (conj Origin (conj Credit (conj A (conj D (conj M eq_refl))))).
Qed.
