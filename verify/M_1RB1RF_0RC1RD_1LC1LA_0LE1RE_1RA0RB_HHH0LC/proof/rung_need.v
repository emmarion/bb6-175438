(* The blanks that a register needs on each rung, from either side. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require reading_table register_climb rung_wake.
From L3 Require Import frozen_word.
Import frozen_word.
Local Open Scope nat_scope.
(* On K1 the register enters the ladder one level lower. *)
Definition topB (b : bool) p : nat := if b then p-1 else p.
Definition needB (b : bool) p : N := wakeNeed (topB b p) p.
Definition holdsB b p w g := rung_wake.onRung (topB b p) w g (needB b p).

(* The ladder already counts the cells of the next register.
   Each of its p+1 digits contributes at most three extra cells. *)
Lemma frozen_width p : 1<=p -> 6*p+10 <= fzcl p <= 9*p+13.
Proof.
  intro H. rewrite fzcl_eq.
  pose proof (rung_wake.Tthr_fzcl p H).
  pose proof (visit_landing.Tthr_range (S p)). lia.
Qed.
