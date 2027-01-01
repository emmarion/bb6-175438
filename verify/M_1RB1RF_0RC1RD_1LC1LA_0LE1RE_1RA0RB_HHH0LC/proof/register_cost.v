(* The word that a register leaves when it overflows (WOv). *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require register_climb register_jump register_round tape_walk register_marker_climb train_left.
Import register_round register_jump register_climb.
Local Open Scope nat_scope.
Definition WOv (Pb : nat) : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blk Pb (Lp Pb - 1)) ++ [0])).
Definition rs_rep := tape_walk.rs_rep_nil.
