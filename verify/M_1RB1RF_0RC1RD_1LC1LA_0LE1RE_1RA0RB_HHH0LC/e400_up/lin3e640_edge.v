From L3 Require lin3e537_cross lin3e583_four lin3e584_plan lin3e584_row lin3e617_path lin3e634_seed lin3e635_stream lin3e637_depth lin3e640_stop.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e635_stream lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked next_input beside lin3e570_lift.emptySlots.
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
Local Opaque profile altitude amount initialBill.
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
Local Open Scope nat_scope.
Local Transparent parent_age horizon.
Local Opaque finalPrice fundedRows through_age.
Definition startValue k := next_input (profile k 1) (amount k 1) 3.
Definition lastInput k a := match a with
 | 0=>amount k 1
 | S b=>finalPrice (profile k) 2 (startValue k) b
 end.
Definition lastPhase a := match a with 0=>3 | S _=>5 end.
Definition endPrices k D a :=
 let d:=profile k 1 in let r:=amount k 1 in
 match a with
 | 0=>due D 10 /\ lastPrices d r 3
 | S b=>let m:=horizon b 10 in let y:=startValue k in
   let e:=profile k (2+b) in let u:=lastInput k (S b) in
   due D (parent_age 3 m) /\ through_age d r 3 m /\ loneAdmission (profile k 2) y /\
   fundedRows (profile k) 2 y b 10 /\ initialBill e u /\ lastPrices e u 5
 end.
