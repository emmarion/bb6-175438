From L3 Require lin3e617_path lin3e626_clock.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e617_path lin3e626_clock.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e570_row.rowIn lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Lemma clock_strict D i j :
 length D=3 -> clockAt D i<clockAt D j -> i<j.
Proof.
 intros L H. pose proof (caller_clock D i) as I. pose proof (caller_clock D j) as J.
 rewrite L in I,J. change (4^3) with 64 in I,J. lia.
Qed.
