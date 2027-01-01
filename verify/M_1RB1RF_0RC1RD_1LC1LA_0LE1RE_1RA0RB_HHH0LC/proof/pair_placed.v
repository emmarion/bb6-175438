(* The form of the tape with a placed token and with a returned one. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require size_level train_left line_descent pair_start.
From L3 Require Import merge_token row_visit.
Import row_visit size_level train_left.
Local Open Scope nat_scope.
Notation stripe := merge_token.blocks.
Definition placed ka i t l w r :=
 walkS l (stripe ka i t) (6*register_jump.LpN (PK ka)+2) (train Long (PK ka) (N.to_nat w) r).
Definition returned ka i t l G r :=
 walkS l (stripe ka i t) (G+2) r.
