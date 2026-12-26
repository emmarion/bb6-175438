From BusyCoq Require BB62 Helper.
From L3 Require lin3e51_wakef.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e201_law lin3e201_apply.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition at_B n g r :=
 lin3e51_wakef.fzB (front (t0 n)) ([S1] *> [S0]^^g *> r).
