From L3 Require lin3e671_law lin3e695_bridge lin3e696_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e695_turn.firstTest lin3e663_drift.forced lin3e606_gate.LevelInv.
From L3 Require Import lin3e695_bridge.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
Local Transparent lin3e663_drift.forced.
From L3 Require Import lin3e696_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Definition firstPrices k := firstEdge k /\ rootCase k (rootDate k).
