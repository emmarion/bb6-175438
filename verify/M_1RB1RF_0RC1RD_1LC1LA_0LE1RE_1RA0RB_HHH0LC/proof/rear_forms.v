(* What a level finds at the far end of the tape: a train, a frozen word, or blanks. *)
From L3 Require register_end.
From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Local Open Scope string_scope.
Local Open Scope nat_scope.
(* What a level finds at the far end of the tape was left there by a register that had one head digit as KE. *)
Definition right_at k v := register_end.leftBy k (register_end.exitHead 1 k) v 0inf.
