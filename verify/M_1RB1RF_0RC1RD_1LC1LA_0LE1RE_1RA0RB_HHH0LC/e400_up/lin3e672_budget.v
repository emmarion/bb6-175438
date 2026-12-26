From L3 Require lin3e108_end lin3e108_tow lin3e15_cross lin3e15_ucls lin3e227_upper lin3e316_wide lin3e318_three lin3e38_sz lin3e41_tow lin3e573_order lin3e657_gap lin3e664_prefix lin3e665_align lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv.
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
From L3 Require Import lin3e38_sz.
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
From L3 Require Import lin3e664_prefix lin3e665_align.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e570_row.rowFund.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e437_six.secondD.
From L3 Require Import lin3e318_three.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e570_row.rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lin3e257_measured.lowD.
From L3 Require Import lin3e9_unit lin3e227_upper lin3e15_ucls lin3e573_order.
Local Open Scope nat_scope.
Local Transparent lin3e257_measured.lowD valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due lin3e223_place.upperP lin3e594_prefix.passGaps lin3e661_place.installed.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e316_wide.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent lin3e570_row.present.
From L3 Require Import lin3e108_end lin3e108_tow lin3e15_cross lin3e15_ucls lin3e38_sz lin3e9_inv lin3e657_gap.
Local Open Scope nat_scope.
Local Opaque UKg tollL KR AP valueAt.
Local Transparent tollL.
Lemma two_landings P :
 RegSz P -> (0<AP P /\ tollL P<=2*AP P)%Z.
Proof.
 intro A. pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 unfold tollL. rewrite (AP_R P A),(UK_R P A). lia.
Qed.
Lemma short_gap d r u h :
 let P:=dP d in let x:=valueAt d r u h in let g:=gapAt d r u h in
 viable d r -> rapid d -> h<u -> (AP P<x<tollL P)%Z ->
 (4096<=g)%N /\ (0<=Z.of_N g-4*(tollL P-x)-12)%Z.
Proof.
 intros P x g [D [A _]] (L & B & _) J X.
 pose proof (proj1 D). fold P in A,H.
 pose proof (two_landings _ A).
 pose proof (aged_mark d r (u-1) h D ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. fold x in E.
 assert (Y:(3*valueAt d r (u-1) h<=x)%Z).
 { destruct (Z_le_dec 0 (valueAt d r (u-1) h));nia. }
 pose proof (KR_R P A) as F. pose proof (AP_R P A) as V.
 pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 unfold g,gapAt. fold P. unfold tollL in X |- *. rewrite (UK_R P A) in X |- *.
 split;lia.
Qed.
Definition leanAt d x K :=
 let P:=dP d in let y:=(x-tollL P+tollL K)%Z in
 1<=K<P /\ dh d<=K /\ (x mod mZ (dh d)=dc d)%Z /\ RangeZG (dcl d) K y.
Lemma lower_landing d x K :
 wide d -> leanAt d x K ->
 let y:=(UKg K-(UKg (dP d)-x))%Z in
 (0<=y)%Z /\ LandG (dcl d) K (Z.to_N y).
Proof.
 intros (_ & _ & _ & Win) (J & L & X & R) y.
 assert (E:y=(x-UKg (dP d)+UKg K)%Z) by (unfold y;lia).
 rewrite E. unfold tollL in R. rewrite <-!UKg_C in R.
 split;[exact (Z.le_trans _ _ _ (N2Z.is_nonneg _) (proj1 R))|].
 exact (landG_down _ _ _ _ _ _ (proj1 J) Win L ltac:(lia) X R).
Qed.
