From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round.
From Coq Require Import List Arith Lia.
Import ListNotations.
Inductive obj := Obj (a : nat) (V : list rt) (T : tailT).
Fixpoint objR (os : list (nat * obj)) : side :=
  match os with
  | [] => 0inf
  | (g, Obj a V T) :: os' => [0]^^g *> [1]^^a *> rs V (tc T *> objR os')
  end.
Definition NBOT := 400.
Definition LEMIN := 600.
Definition Mst (K : list nat) (n : nat) (X : list rt) (T : tailT) (os : list (nat * obj)) : Q * tape :=
  cfgR (ls 0inf K) n X (tc T *> objR os).
