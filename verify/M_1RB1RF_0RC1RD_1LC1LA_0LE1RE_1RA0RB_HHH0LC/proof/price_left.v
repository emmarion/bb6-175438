(* What a register of width P does at a gap: the price it has left, the word that it leaves, and that word read as a list. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import child_collision.
Import ListNotations.
Import Individual62 child_collision child_collision_stack.
Local Open Scope nat_scope.
(* The frozen words behind the register, with the gaps gs in front of them. *)
Fixpoint memR (P c : nat) (gs : list nat) (R : side) : side :=
  match gs with [] => R | g :: gs' => [S0]^^g *> D7 (Vpl (S P)) ([S0]^^c *> memR P c gs' R) end.
