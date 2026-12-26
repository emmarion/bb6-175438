From L3 Require lin3e221_loop lin3e38_lvl lin3e39_inst lin3e41_tow lin3e569_track lin3e627_cost lin3e653_site lin3e654_focus lin3i14_e636_cut lin3i14_e647_cut.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e41_tow.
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
From L3 Require Import lin3e569_track.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3i14_e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
From L3 Require Import lin3e38_lvl.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3i14_e636_ports.visits lin3e637_credit.readyChild lin3e584_row.profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3i14_e626_kind.nextKind lin3i14_e626_kind.nextSize lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e642_call.frameRows.
Local Open Scope nat_scope.
Local Opaque lin3e642_call.frameRows lin3e640_stop.atTen.
From L3 Require Import lin3i14_e647_cut.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund capped lin3e570_row.rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e627_cost lin3e39_inst.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund capped lin3e570_row.rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lamT kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund capped lin3e636_base.clockState firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_site lin3i14_e636_cut.
Local Open Scope nat_scope.
Local Transparent capped lin3i14_e636_ports.visits lin3e570_row.present.
Local Opaque stamp lin3e653_find.limitAt lin3e653_find.lostAt firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY fourthAge.
From L3 Require Import lin3e654_focus.
Lemma pin_change n d r i Q m u s A :
 7<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timed (S i) Q ->
 capped n i Q d r m A -> returns n s d r m A ->
 u<=m -> (u<m -> failsPrice d r u /\ landsUntil d r u) ->
 returns n (update s (S i) d r m u) d r u A.
Proof.
 intros K P L T V O U H. unfold update.
 destruct (Nat.ltb_spec u m) as [B|B].
 - destruct (H B) as [F Y]. intros R w c S0 [Z0 _].
   destruct (ledger_shape _ _ _ _ _ _ Z0) as (G & a & b & t & W & _). subst w.
   destruct (visit_cutoff n i Q A m d r u G a b t R c (proj1 V) B S0 F Y)
     as (j & (J & dst & Run & End) & _).
   exists dst. split;[exact Run|]. exact (pin_exact _ _ _ _ _ _ _ _ _ _ _ _ _ K P L (stamp_eq _ _ u T) F Y J End).
 - assert (u=m) by lia. subst u. exact O.
Qed.
