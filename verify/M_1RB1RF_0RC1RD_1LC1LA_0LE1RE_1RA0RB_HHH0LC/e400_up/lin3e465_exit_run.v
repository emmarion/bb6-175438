From L3 Require lin3e465_origin_run.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e123_chk lin3e459_join lin3e464_plan lin3e463_exit lin3e461_exit lin3e465_origin lin3e465_sweep lin3e465_exit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem blank_high6 :
 exists T total, lower795 T /\ high_credit T total /\ reaches6 after_high (den T 0inf) total.
Proof.
 destruct lin3e465_origin_run.before_two as (R & T & base & src & Origin & Hi & Path & (it & Eq & M) & S).
 destruct (sweep_stored6 base src Path S) as (W & Rt & g & its & more & Old & G & A & D & F & K).
 rewrite Eq in K.
 pose proof (consume _ _ _ _ _ _ (sweep_one _ _ _ it test_border I M) K) as Run.
 assert (B:Forall fzI higher_rows) by (repeat constructor).
 destruct (apply_section _ _ _ _ _ _ high_test B Hi Run) as (high & H & J & E).
 exists T. eexists. split;[exact Origin|]. split;[|exact E].
 exists R,base,it,W. exists Rt,g,its,more,high.
 exact (conj Old (conj G (conj A (conj D (conj F (conj Eq (conj M (conj H (conj J eq_refl))))))))).
Qed.
