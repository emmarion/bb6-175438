From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e36_res lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e478_moves lin3e705_end.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition finalPlan n h := plan (level n) (tailOffset (S n)) (turnsLeft (S n) h-1).
Definition rearRuns n h a t g R :=
 let k:=level n in let i:=i0K k+(a-2) in
 runsL k (trlO k i t g [] (finalPlan n h)) R.
