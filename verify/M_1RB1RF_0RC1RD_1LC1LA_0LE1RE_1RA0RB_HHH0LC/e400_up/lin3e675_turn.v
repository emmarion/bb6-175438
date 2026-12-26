From L3 Require lin3e227_upper lin3e318_three lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e675_drop.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper.
Import ListNotations.
From L3 Require Import lin3e41_tow.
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
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shifted lin3e635_stream.beside.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize.
From L3 Require Import lin3e573_order.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice capital lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e636_ports.visits lin3e570_row.present.
Local Opaque lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile.
Local Opaque lin3e634_seed.next_input lin3e570_row.rowPrice lin3e570_row.rowFund lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
From L3 Require Import lin3e664_head.
Local Open Scope nat_scope.
Local Opaque pays lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e570_row.rowFund.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e437_six.secondD.
From L3 Require Import lin3e659_bound lin3e318_three.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e570_row.rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lin3e257_measured.lowD.
From L3 Require Import lin3e663_drift lin3e227_upper lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lin3e257_measured.lowD valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due lin3e223_place.upperP lin3e594_prefix.passGaps lin3e661_place.installed.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque wideMarker.
Local Transparent lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg tollL lin3e9_unit.KR lin3e9_unit.AP valueAt.
Local Open Scope nat_scope.
Local Transparent lin3e594_prefix.passGaps valueAt tollL.
Local Open Scope nat_scope.
Local Opaque lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e672_lean.walks.
Local Open Scope nat_scope.
Local Transparent pays.
From L3 Require Import lin3e675_drop.
Local Open Scope nat_scope.
Definition canTurn d r u :=
 let h:=wideMarker d r u in let x:=valueAt d r u h in
 pays d r u \/ (forced d r u /\ (x<tollL (dP d))%Z /\ exists K,dropAt d x K).
Lemma turn_forces d r u :
 rapid d -> canTurn d r u -> forced d r u.
Proof.
 intros A [P|[F _]];[|exact F].
 exact (Z.lt_le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 A))))) P).
Qed.
Local Transparent lin3e672_lean.walks.
