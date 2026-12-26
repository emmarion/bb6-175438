From L3 Require lin3e221_loop lin3e257_measured lin3e41_tow lin3e504_hist lin3e525_depth lin3e525_plan lin3e525_relay lin3e570_row lin3e669_entry lin3e669_origin lin3e673_free lin3e674_clock lin3e91_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e525_depth lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e525_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e91_chain.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild lin3e584_row.profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e643_bridge.at_frame lin3e642_call.frameRows.
Local Transparent lin3e643_bridge.at_frame lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e642_call.frameRows lin3e640_stop.atTen.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e636_ports.visits present.
Local Opaque lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input rowPrice rowFund lin3e550_first.firstPrice rowIn present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile rowFund.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e437_six.secondD lin3e636_base.clockState.
From L3 Require Import lin3e504_hist lin3e525_plan lin3e257_measured.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date lin3e573_order.valueAt lowD.
From L3 Require Import lin3e669_origin.
Local Open Scope nat_scope.
Local Transparent lowD lin3e573_order.valueAt.
From L3 Require Import lin3e525_relay.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due lin3e223_place.upperP lin3e594_prefix.passGaps lin3e661_place.installed.
From L3 Require Import lin3e669_entry.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent present.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg lin3e227_upper.tollL lin3e9_unit.KR lin3e9_unit.AP lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Transparent lin3e594_prefix.passGaps lin3e573_order.valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e673_free.
Local Open Scope nat_scope.
Local Opaque lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e672_lean.walks.
From L3 Require Import lin3e674_clock.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e578_head.rootCall lin3e437_six.secondD lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e558_idle.rootStock.
Local Open Scope nat_scope.
Local Transparent lowD lin3e540_touch.atDate lin3e223_place.upperP.
Theorem root_walk n m :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e525_relay.roomAt n m ->
 walkingVisits (dP d) (rowIn d r) m (onRoot n).
Proof.
 intros k d r K Room R j t c w T B H Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 exact (free_walk n (Fb1R (S n)) R j t c T w (earlier_room n j m ltac:(lia) Room) H Act).
Qed.
