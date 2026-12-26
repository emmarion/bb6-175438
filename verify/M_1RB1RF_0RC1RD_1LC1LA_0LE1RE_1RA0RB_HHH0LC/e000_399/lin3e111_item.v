From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3c3_marker lin3e51_sweepv lin3e93_sweep lin3e107_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Inductive item := XO (o : sobj) | XM (h : N).
Fixpoint itemsV (its : list item) (rr : side) : side :=
  match its with
  | [] => rr
  | XO o :: t => objsV [o] (itemsV t rr)
  | XM h :: t => mk6 *> [S0]^^(N.to_nat h) *> itemsV t rr
  end.
Definition vitemX (s : sst) (it : item) : option sst := match it with XO o => vobjX s o | XM h => vmk s h end.
Fixpoint vsweepY (s : sst) (its : list item) : option sst :=
  match its with [] => Some s | it :: t => match vitemX s it with Some s1 => vsweepY s1 t | None => None end end.
