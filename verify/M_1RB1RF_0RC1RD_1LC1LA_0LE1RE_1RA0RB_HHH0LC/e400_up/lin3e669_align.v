From L3 Require lin3e15_ucls lin3e257_measured lin3e259_index lin3e323_land lin3e41_tow lin3e504_class lin3e504_hist lin3e530_ledger lin3e544_head lin3e548_cut lin3e567_order lin3e573_order lin3e594_pass lin3e594_prefix lin3e653_find lin3e664_prefix lin3e664_solid lin3e665_align lin3e669_origin lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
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
From L3 Require Import lin3e544_head lin3e530_ledger.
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
From L3 Require Import lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice capital lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e636_ports.visits lin3e570_row.present.
Local Opaque limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input lin3e570_row.rowPrice lin3e570_row.rowFund lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
From L3 Require Import lin3e664_prefix lin3e665_align.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e570_row.rowFund.
From L3 Require Import lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e437_six.secondD lin3e636_base.clockState.
From L3 Require Import lin3e323_land lin3e504_hist lin3e504_class lin3e257_measured lin3e259_index lin3e530_ledger lin3e594_prefix lin3e544_head.
Local Open Scope nat_scope.
Local Transparent rootShape lin3e570_row.rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lowD.
From L3 Require Import lin3e669_origin lin3e664_solid lin3e653_find lin3e9_unit lin3e15_ucls lin3e573_order lin3e594_pass lin3e567_order.
Local Open Scope nat_scope.
Local Transparent lowD valueAt.
Definition limitMarker d r u m :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) m.
Definition rootLen k Q :=
 limitMarker (lowD k 3) (lin3e504_hist.due k 0) Q (markerAt 2 Q).
Lemma bottom_land k C Q i :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e548_cut.firstOver k C -> C<=Q -> i<=markerAt 2 Q ->
 (dlo d<=valueAt d r Q i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r Q i)).
Proof.
 intros d r K F L J B.
 pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le (Q+1) 2).
 unfold markerAt in J. destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 unfold d,r. rewrite bottom_price by lia.
 exact (proj2 (lin3e504_class.marker_class k (S Q) i ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Theorem bottom_long k C u :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e548_cut.firstOver k C -> C<=u -> durable d r u.
Proof.
 intros d r K F U v i L J B.
 refine (bottom_land k C v i K F ltac:(lia) _ B).
 unfold markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono u (v+1) 2 ltac:(lia))).
Qed.
Lemma floor_value d r C i :
 viable d r -> i<=C -> (dlo d<=valueAt d r C i)%Z.
Proof.
 intros (D & A & B & R) L.
 pose proof (mark_order d r 0 0 C i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
 unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
 exact (Z.le_trans _ _ _ R V).
Qed.
Local Opaque lin3e504_hist.due lowD.
Theorem first_prefix k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=rootLen k C in
 7<=k -> lin3e548_cut.firstOver k C ->
 h<=markerAt 2 C /\ markerAt 2 C<=C /\
 intact d r (S C) h /\ paidSteps d r C h.
Proof.
 intros d r h K F.
 destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) (markerAt 2 C)) as (J & _ & G).
 change (h<=markerAt 2 C) in J.
 assert (U:markerAt 2 C<=C).
 { unfold markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. }
 split;[exact J|]. split;[exact U|].
 destruct (proj1 (bottom_ready k K)) as (D & A & B & R).
 fold d r in D,A,B,R.
 assert (Offer:forall i,i<h -> (dlo d<=valueAt d r C i<=AP (dP d))%Z).
 { intros i I. split;[|apply Z.leb_le,G,I].
   exact (floor_value d r C i (proj1 (bottom_ready k K)) ltac:(lia)). }
 split.
 - unfold intact,solid,saved,ledger,tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   exact (proj2 (proj2 (proj2 (proj2 (bottom_ledger k 3 ltac:(lia))))) _ (Offer i ltac:(lia))).
 - intros i I. split.
   + exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Offer i I))).
   + exact (bottom_land k C C i K F (le_n _) ltac:(lia) (Offer i I)).
Qed.
