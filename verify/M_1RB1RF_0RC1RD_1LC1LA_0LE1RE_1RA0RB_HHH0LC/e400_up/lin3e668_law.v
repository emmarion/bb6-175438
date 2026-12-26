From L3 Require lin3e548_cut lin3e549_bounds lin3e595_calls lin3e653_start.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e549_bounds.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e595_calls.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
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
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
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
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e595_calls.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_start.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e636_ports.visits lin3e570_row.present.
Local Opaque lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input lin3e570_row.rowPrice lin3e570_row.rowFund lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e570_row.rowFund.
From L3 Require Import lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e437_six.secondD lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Opaque lin3e437_six.secondD.
Definition finalCall C := (C-12)/4.
Lemma final_bounds k C :
 let x:=horizonX k in let m:=finalCall C in
 7<=k -> lin3e548_cut.firstOver k C ->
 x<=m /\ callDate m<C<=callDate (S m).
Proof.
 intros x m K F. pose proof (computed_second k K) as X.
 assert (B:callDate x<C).
 { destruct (le_lt_dec C (callDate x)) as [H|H];[|exact H].
   exact (False_rect _ (proj2 F (regular_limit k x C K X H))). }
 unfold m,finalCall,callDate in *. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Local Transparent lin3e437_six.secondD.
