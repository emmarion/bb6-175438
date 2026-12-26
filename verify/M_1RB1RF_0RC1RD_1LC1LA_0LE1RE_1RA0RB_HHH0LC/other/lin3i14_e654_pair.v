From L3 Require lin3e221_loop lin3e41_fin lin3e437_six lin3e554_source lin3e565_tail lin3e570_row lin3e572_step lin3e584_plan lin3e584_row lin3e597_fund lin3e636_base lin3e641_early lin3e642_pay lin3e650_pair lin3e650_root lin3e653_site lin3e653_start lin3e654_pair lin3i14_e650_pair lin3i14_e654_keep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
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
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e572_step.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e636_base.
Local Open Scope nat_scope.
Local Opaque profile altitude amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3i14_e636_ports.visits lin3e637_credit.readyChild clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3i14_e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ altitude lin3i14_e626_kind.nextKind lin3i14_e626_kind.nextSize lin3e637_depth.deepState.
From L3 Require Import lin3e642_pay.
Local Open Scope nat_scope.
Local Opaque lin3e642_call.frameRows.
Local Open Scope nat_scope.
Local Opaque lin3e642_call.frameRows lin3e640_stop.atTen.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3i14_e647_cut.capped rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e554_source lin3e636_base.
Local Open Scope nat_scope.
Local Transparent rowFund lin3i14_e647_cut.capped rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e641_early.
Local Open Scope nat_scope.
Local Opaque rowFund profile amount rowIn secondD.
From L3 Require Import lin3e650_pair lin3i14_e650_pair.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice visits_left thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3i14_e650_root.hasLimit rowFund lin3i14_e647_cut.capped clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_start lin3e653_site.
Local Open Scope nat_scope.
Local Transparent lin3i14_e647_cut.capped lin3i14_e650_root.hasLimit lin3i14_e636_ports.visits present.
Local Opaque stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY fourthAge.
Local Open Scope nat_scope.
Local Opaque lin3e654_focus.pinned present.
From L3 Require Import lin3i14_e654_keep.
Local Open Scope nat_scope.
Local Opaque lin3e654_focus.pinned secondD.
From L3 Require Import lin3e654_pair.
Theorem pin_fourth n a :
 let k:=level n in let d:=profile k 0 in let r:=amount k 0 in
 k=a+7 -> tracked n (lowerSite k) 2 (visitDate (prefix2 k)) d r
    (thirdLength (horizonY k)) (callerState n (prefix2 k) d r).
Proof.
 intros k d r E. assert (K:7<=k) by lia.
 set (x:=horizonX k). set (y:=horizonY k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 split;[exact (fourth_limit n a x y E X Y)|].
 pose proof (proj2 (third_room k a x y E X Y)) as W.
 change (visits_left (S a)<=thirdLength y) in W. pose proof (left_enough (S a)).
 assert (Z0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);change (visits_left (S a)<=(y-9)/4) in W;lia).
 refine (pin_caller n _ (prefix1 k) _ _ y d r Z0 (third_limit n x y K X Y) (pin_third n K) _).
 intros i L. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
 rewrite (start_regular k x ltac:(lia) X).
 pose proof (proj1 (proj2 Y)).
 exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)).
Qed.
