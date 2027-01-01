(* A register given by its word meets a marker, and several rounds of such a register in one jump. *)
From L3 Require tape_walk register_cost price_register sweep_round digit_pass.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require machine_rules sweep_tape register_round register_jump word_block word_value.
Import machine_rules sweep_tape sweep_round register_round digit_pass register_jump tape_walk word_block price_register word_value(Ew, edg).
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition reg (hb : bool) (w : list ps) : list rt := enc ((2 :: [hdd hb]) ++ dg w ++ [0])%nat.
