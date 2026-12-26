From L3 Require lin3e270_range lin3e316_wide lin3e579_age lin3e581_range lin3e584_row lin3e592_base lin3e641_band lin3e641_seed lin3e648_wide lin3e653_find lin3e658_general lin3e686_pay lin3e695_high lin3e695_line lin3e695_turn lin3e729_row lin3e783_service lin3e783_test lin3e783_width.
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
Local Opaque profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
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
Local Opaque lin3e644_row.rowFacts lin3e644_drive.depthTests.
From L3 Require Import lin3e648_wide lin3e641_seed.
Local Open Scope nat_scope.
Local Transparent lin3e644_row.rowFacts lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital profile.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund profile lin3e584_plan.amount lin3e570_row.rowIn lin3e437_six.secondD.
From L3 Require Import lin3e648_wide.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e650_root.hasLimit lin3e570_row.rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e650_root.hasLimit lin3e636_ports.visits lin3e570_row.present.
Local Opaque limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Transparent profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input lin3e570_row.rowPrice lin3e570_row.rowFund lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present.
From L3 Require Import lin3e658_general.
Local Open Scope nat_scope.
Local Opaque profile.
Local Open Scope nat_scope.
Local Opaque lin3e664_head.pays lin3e570_row.present lin3e666_tail.flexible.
Local Open Scope nat_scope.
Local Opaque profile lin3e570_row.rowFund.
Local Open Scope nat_scope.
Local Opaque lin3e674_clock.walkingVisits.
From L3 Require Import lin3e695_turn lin3e695_line lin3e695_high lin3e729_row.
Local Open Scope nat_scope.
Local Opaque wrapRow lin3e729_caller.returnFields lin3e20_zone.runsZ.
From L3 Require Import lin3e316_wide lin3e641_band lin3e641_seed lin3e584_row lin3e686_pay lin3e783_width lin3e783_test lin3e783_service lin3e592_base lin3e270_range lin3e581_range lin3e579_age.
Local Open Scope nat_scope.
Lemma marked_early k z r a B m :
 let d:=profile k z in let u:=limitAt d r m in
 1<=z -> k=z+a+6 -> rowTerms k z r a B -> u<m -> markedFrom d r u.
Proof.
 intros d u L K H J.
 destruct (positive_row k z ltac:(lia) ltac:(lia)) as (D & Reg & C).
 destruct (proj1 H) as (Credit & Div & Low).
 assert (Late:k<lock z u).
 { apply (clock_aligned _ _ _ _ K).
   destruct (lt_dec (bound_age a) u);[assumption|].
   destruct (proj1 (proj2 (limit_spec d r m))) as [T|T];fold u in T;[lia|].
   exact (False_rect _ (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ T
     (credit_high k _ d r a u ltac:(lia) Credit D eq_refl ltac:(lia))))). }
 apply (marked_later d r u D).
 - rewrite Z.add_comm. exact (proj2 (proj2 (proj2 (proj2 (profiles k z ltac:(lia) ltac:(lia)))))).
 - apply (proj2 (youngest _ _ _ D C)).
   exact (prior_width (S (rowIndex z)) _ (u-u/2) (span k (rowIndex z)) Div
     ltac:(pose proof (prior_lock k z u u Late (le_n u));unfold childH in *;lia)).
Qed.
Lemma ready_early k z r a B m :
 let d:=profile k z in let u:=limitAt d r m in
 1<=z -> k=z+a+6 -> rowTerms k z r a B -> readyRow d r (3+z) u m.
Proof.
 intros d u L K H J.
 destruct (positive_row k z ltac:(lia) ltac:(lia)) as (D & Reg & C).
 pose proof (proj1 (proj2 (input_rules k z r a B 5 L K H))) as Pos.
 pose proof (marked_early k z r a B m L K H J) as Mark.
 destruct (broad_profile k z ltac:(lia) ltac:(lia)) as (_ & Rap & Wide).
 split;[exact (conj D (conj (proj1 Reg) (conj Pos (proj2 (proj2 (proj1 H))))))|].
 split;[replace (3+z) with (S (S (S z))) by lia;reflexivity|].
 split;[exact Rap|]. split.
 - intros v i U I X. exact (proj1 (proj2 (wide_properties d D Wide)) _ (Mark v i U I) X).
 - exact (conj (profiles_lined k z ltac:(lia) ltac:(lia)) Mark).
Qed.
