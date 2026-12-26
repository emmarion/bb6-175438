From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e584_row lin3e626_kind lin3e640_edge lin3e640_stop lin3e655_edge.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e584_row lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Opaque profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild.
From L3 Require Import lin3e640_stop.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque atTen lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
From L3 Require Import lin3e640_edge.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude nextKind nextSize lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque atTen.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital profile.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund profile lin3e584_plan.amount lin3e570_row.rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.visits lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Transparent profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input lin3e570_row.rowPrice lin3e570_row.rowFund lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque profile.
From L3 Require Import lin3e655_edge.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque profile lin3e570_row.rowFund.
From L3 Require Import lin3e20_zone.
Local Open Scope nat_scope.
Local Opaque runsZ.
From L3 Require Import lin3e655_edge lin3e640_stop lin3e640_edge.
Local Open Scope nat_scope.
Definition preservedEdge k a w R :=
 let d:=profile k (S a) in let r:=lastInput k a in let h:=lastPhase a in
 let q:=S (Pnx (dP d)) in
 exists s p rho v,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\ atTen d r h v w.
Lemma edge_tail k a w R : preservedEdge k a w R -> lastTail k a R.
Proof.
 intros (s & p & rho & v & L & V & Rear & _).
 exists s,p,rho,v. exact (conj L (conj V Rear)).
Qed.
