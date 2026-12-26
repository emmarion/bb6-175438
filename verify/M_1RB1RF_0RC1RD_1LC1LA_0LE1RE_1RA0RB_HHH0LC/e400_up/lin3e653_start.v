From L3 Require lin3e41_fin lin3e437_six lin3e550_first lin3e554_source lin3e565_tail lin3e566_law lin3e570_block lin3e596_link lin3e597_cut lin3e597_fund lin3e639_end lin3e642_call lin3e643_bridge lin3e650_second lin3e650_third lin3e653_find.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e550_first.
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
From L3 Require Import lin3e639_end.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild lin3e584_row.profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e637_depth.deepState.
From L3 Require Import lin3e642_call.
Local Open Scope nat_scope.
Local Opaque lin3e638_origin.postShort.
From L3 Require Import lin3e643_bridge.
Local Open Scope nat_scope.
Local Opaque at_frame frameRows.
Local Transparent at_frame lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque frameRows lin3e640_stop.atTen.
From L3 Require Import lin3e639_end.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e570_block lin3e596_link lin3e566_law lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin lin3e554_source lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_second lin3e650_third.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowIn secondD.
Local Open Scope nat_scope.
Local Transparent frameRows.
Local Opaque lin3e570_row.rowPrice firstPrice lin3e642_pay.visits_left thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque limitAt firstPrice lin3e639_end.atDepth.
Definition horizonX k := limitAt (secondD k) (initialUpper k)
  (lin3e639_end.atDepth (frameRows k) (k-7) 11).
Definition horizonY k := limitAt (d4K k 0 0 0) (thirdValue k 0)
  (thirdLength (horizonX k)).
Lemma computed_second k : 7<=k -> firstPrice k (horizonX k).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 assert (U:x<lin3e639_end.atDepth (frameRows k) (k-7) 11).
 { pose proof (proj1 (last_funded_age (frameRows k) (k-7) 11 x (frame_len k)
    ltac:(replace (k-7+7) with k by lia;exact X))). lia. }
 assert (E:horizonX k=x).
 { apply limit_eq. split;[lia|]. split.
   - right. exact (proj2 (proj2 (proj2 (proj2 (proj1 (second_loss k x K X)))))).
   - intros i I. exact (proj2 (price_bounds _ _ _ (regular_paid3 k x i ltac:(lia) X I))). }
 rewrite E. exact X.
Qed.
Lemma computed_third k : 7<=k -> thirdLimit k (horizonX k) (horizonY k).
Proof.
 intro K. pose proof (computed_second k K) as X.
 destruct (lin3e597_cut.regular_limit k _ ltac:(lia) X) as (y & Y & _).
 pose proof (proj1 (proj2 Y)) as U.
 assert (E:horizonY k=y).
 { apply limit_eq. split;[exact U|]. split.
   - destruct (Nat.eq_dec y (thirdLength (horizonX k))) as [->|N];[left;reflexivity|].
     right. exact (proj2 (proj2 (proj2 (proj2 (proj1 (third_loss k _ _ K X Y ltac:(lia))))))).
   - intros i I. exact (proj2 (price_bounds _ _ _
       (proj2 (fund_regular k _ y i ltac:(lia) X Y ltac:(lia)) I))). }
 rewrite E. exact Y.
Qed.
