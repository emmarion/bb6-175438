From L3 Require lin3e221_loop lin3e705_gate lin3e706_single.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn.
From L3 Require Import lin3e705_gate lin3e706_single.
Import ListNotations.
Local Open Scope nat_scope.
Definition behind n q g R :=
 rearRuns n (tailPairs q) (tailBase (level n) q) (tailWait q) g R.
