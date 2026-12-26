From L3 Require lin3e223_place lin3e709_stock lin3e714_law lin3e715_walk.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Local Open Scope nat_scope.
Local Opaque lin3e663_drift.forced lin3e606_gate.LevelInv.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
Local Transparent lin3e663_drift.forced.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e709_stock lin3e714_law lin3e715_walk.
Local Open Scope nat_scope.
Local Opaque upperP sweepSize lin3e708_row.stock joinedSize.
Theorem joined_seven :
 Z.of_nat (joinedSize 3 3484)=438384150%Z.
Proof.
 change (Z.of_nat (sweepSize 3 3484+upperP 7+4+18)=438384150%Z).
 rewrite Nat2Z.inj_add,size_past. reflexivity.
Qed.
