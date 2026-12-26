From BusyCoq Require BB62.
From BusyCoq Require Import Individual62.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Definition q_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Lemma q_eqb_true a b : q_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
