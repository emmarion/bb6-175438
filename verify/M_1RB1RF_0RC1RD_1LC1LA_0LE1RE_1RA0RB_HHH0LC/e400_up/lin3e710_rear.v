From L3 Require lin3e223_place lin3e257_measured lin3e37_lean lin3e504_hist lin3e594_prefix lin3e659_bound lin3e664_solid lin3e710_exact lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e257_measured lin3e504_hist lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e659_bound lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn.
From L3 Require Import lin3e223_place lin3e710_exact lin3e594_prefix lin3e664_solid lin3e37_lean lin3e93_sweep.
Local Open Scope nat_scope.
Definition headCount k q := wideMarker (lowD k 3) (lin3e504_hist.due k 0) (S q).
Definition headGaps k q :=
 passGaps (lowD k 3) (lin3e504_hist.due k 0) (S (S q)) (headCount k q).
Definition paidHead k q :=
 intact (lowD k 3) (lin3e504_hist.due k 0) (S (S q)) (headCount k q).
Definition exactHead k q :=
 let g:=externalGap k q in (L6K k<=g)%N /\
 (3*p4 (upperP k)<=Z.of_N g+2 /\ 15*(Z.of_N g-4)=tokenPrice k q)%Z /\ paidHead k q.
