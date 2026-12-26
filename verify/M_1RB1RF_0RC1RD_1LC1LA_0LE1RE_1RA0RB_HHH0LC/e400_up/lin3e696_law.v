From L3 Require lin3e670_initial lin3e695_law lin3e696_last.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e695_law lin3e670_initial.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
From L3 Require Import lin3e696_last.
Local Open Scope nat_scope.
Definition rootCase k C := rootFirst k C \/ rootFull k C \/ rootEmpty k C.
