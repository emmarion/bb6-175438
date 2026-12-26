From L3 Require lin3e537_cross lin3e583_four lin3e584_row lin3e635_stream lin3e637_depth lin3e640_edge lin3e640_stop lin3e642_call lin3e642_clock.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e584_row.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e635_stream.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e583_four.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit initialBill lin3e630_seed.fourFund parent_age.
Local Open Scope nat_scope.
Local Transparent parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e637_depth.
Local Open Scope nat_scope.
Local Opaque profile lin3e584_plan.altitude lin3e584_plan.amount initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild.
From L3 Require Import lin3e640_stop.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque atTen lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shifted beside.
Local Opaque horizon.
From L3 Require Import lin3e640_edge.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize deepState.
From L3 Require Import lin3e642_clock lin3e642_call.
Local Open Scope nat_scope.
Local Opaque frameRows.
Definition later_tests k b :=
 let y:=startValue k in let e:=profile k (2+b) in let u:=lastInput k (S b) in
 loneAdmission (profile k 2) y /\ fundedRows (profile k) 2 y b 10 /\
 initialBill e u /\ lastPrices e u 5.
Lemma later_prices k b :
 k=S b+7 -> later_tests k b -> endPrices k (frameRows k) (S b).
Proof.
 intros E T. pose proof (fifth_time b).
 exact (conj (frame_ready k (S b) (parent_age 3 (horizon b 10)) E ltac:(lia))
    (conj (fifth_through k b E) T)).
Qed.
