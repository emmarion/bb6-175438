From L3 Require lin3e437_six lin3e554_source lin3e653_start lin3e668_law lin3e671_law lin3e671_return lin3e695_turn.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e653_start lin3e668_law lin3e437_six lin3e554_source lin3e671_return lin3e671_law lin3e695_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque firstTest lin3e663_drift.forced lin3e606_gate.LevelInv.
Definition firstEdge k :=
 allTests firstTest k /\ firstTest (secondD k) (initialUpper k) 1 (S (finalCall (rootDate k))) (horizonX k).
