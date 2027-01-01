(* The number of a level counted from the number of rows above its root. *)
From L3 Require machine_rules.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition level n := S (S n)+2.
