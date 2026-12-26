From L3 Require lin3e257_measured lin3e305_room lin3e318_ratio lin3e318_three lin3e323_land lin3e38_lvl lin3e502_date lin3e504_band lin3e504_class lin3e504_hist lin3e504_update lin3e505_pay lin3e530_ledger lin3e548_cut lin3e549_bounds lin3e570_row lin3e573_order lin3e594_prefix lin3e641_early lin3e653_start lin3e658_lower lin3e664_prefix lin3e668_law.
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
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e530_ledger.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
From L3 Require Import lin3e38_lvl.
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
From L3 Require Import lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3e647_cut.capped rowPrice capital lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e641_early.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_start.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e636_ports.visits present.
Local Opaque lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input rowPrice rowFund lin3e550_first.firstPrice rowIn present.
From L3 Require Import lin3e658_lower.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
From L3 Require Import lin3e664_prefix.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile rowFund.
From L3 Require Import lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e437_six.secondD lin3e636_base.clockState.
From L3 Require Import lin3e668_law lin3e323_land lin3e504_hist lin3e504_class lin3e504_band lin3e505_pay lin3e502_date lin3e658_lower lin3e641_early lin3e257_measured lin3e318_ratio lin3e318_three lin3e305_room lin3e530_ledger lin3e594_prefix lin3e504_update.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape rowIn.
Local Opaque lin3e540_touch.atDate first_date valueAt lowD.
Local Transparent lowD valueAt.
Lemma bottom_cash k u :
 6<=k -> rowIn (lowD k 3) (lin3e504_hist.due k 0) u=lin3e504_hist.due k u.
Proof.
 intro K. induction u as [|u IH];[reflexivity|].
 rewrite due_step by exact K. rewrite <-IH. reflexivity.
Qed.
Lemma bottom_price k u j :
 6<=k -> valueAt (lowD k 3) (lin3e504_hist.due k 0) u j=mark k (S u) j.
Proof.
 intro K. rewrite mark_out by exact K. unfold exitPay. rewrite <-(bottom_cash k u K). reflexivity.
Qed.
Lemma bottom_writes k u m :
 6<=k -> 0<u -> saved (lowD k 3) (lin3e504_hist.due k 0) u m=writes k u m.
Proof.
 intros K U. unfold saved,ledger,writes. apply map_ext. intro i.
 change (valueAt (lowD k 3) (lin3e504_hist.due k 0) (u-1) i=mark k u i).
 rewrite bottom_price by exact K. replace (S (u-1)) with u by lia. reflexivity.
Qed.
Lemma bottom_ready k :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> viable d r /\ rapid d.
Proof.
 intros d r K.
 destruct (due_band k 0 ltac:(lia) ltac:(lia)) as [Lo [_ B]].
 pose proof (regPL k 1 ltac:(lia)) as Reg.
 split.
 - exact (conj (proj1 (bottom_ledger k 3 ltac:(lia))) (conj Reg (conj B Lo))).
 - split;[change (16<=68317413376)%Z;lia|].
   exact (conj (kap_all k 0 ltac:(lia)) (toll_ratio _ Reg)).
Qed.
Lemma bottom_age k C :
 7<=k -> lin3e548_cut.firstOver k C -> 2*first_date k+2<=C.
Proof.
 intros K F. destruct (final_bounds k C K F) as [J L].
 pose proof (early_limit k (k-7) _ ltac:(lia) (computed_second k K)).
 pose proof (age_floor (S (S (S (k-7))))).
 pose proof (proj2 (correct_date k k) ltac:(lia)).
 unfold callDate in L. lia.
Qed.
