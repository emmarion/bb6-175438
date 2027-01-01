(* The height of a child from the heights of its two parts. *)
From L3 Require register_state.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition z3 (q p:nat) := (S p+S q)%nat.
