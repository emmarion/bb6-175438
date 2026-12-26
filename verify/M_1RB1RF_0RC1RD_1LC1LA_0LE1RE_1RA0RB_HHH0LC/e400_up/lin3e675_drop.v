From L3 Require lin3e108_end lin3e108_tow lin3e15_ucls lin3e227_upper lin3e316_wide lin3e318_three lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order lin3e594_pass lin3e594_prefix lin3e657_gap lin3e664_prefix lin3e664_solid lin3e672_budget lin3e672_lean lin3e9_inv lin3e9_unit.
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
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e530_ledger.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shifted lin3e635_stream.beside.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize.
From L3 Require Import lin3e573_order.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e647_cut.capped rowPrice capital lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e647_cut.capped lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped lin3e636_ports.visits present.
Local Opaque lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile.
Local Opaque lin3e634_seed.next_input rowPrice rowFund lin3e550_first.firstPrice rowIn present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
From L3 Require Import lin3e664_prefix.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile rowFund.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e437_six.secondD.
From L3 Require Import lin3e318_three lin3e530_ledger lin3e594_prefix.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date valueAt lin3e257_measured.lowD.
From L3 Require Import lin3e664_solid lin3e9_unit lin3e227_upper lin3e15_ucls lin3e573_order lin3e594_pass.
Local Open Scope nat_scope.
Local Transparent lin3e257_measured.lowD valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due lin3e223_place.upperP passGaps lin3e661_place.installed.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e316_wide.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent present.
From L3 Require Import lin3e108_end lin3e108_tow lin3e15_ucls lin3e9_inv lin3e657_gap.
Local Open Scope nat_scope.
Local Opaque UKg tollL KR AP valueAt.
From L3 Require Import lin3e672_budget.
Local Open Scope nat_scope.
Local Transparent passGaps valueAt tollL.
From L3 Require Import lin3e672_lean.
Local Open Scope nat_scope.
Local Opaque afterLean behindLean walks.
Local Open Scope nat_scope.
Local Transparent walks afterLean behindLean.
Definition dropAt d x K :=
 let P:=dP d in let y:=(UKg K-(UKg P-x))%Z in
 1<=K<P /\ (0<=y)%Z /\ LandG (dcl d) K (Z.to_N y).
Lemma wide_drop d x K : wide d -> leanAt d x K -> dropAt d x K.
Proof. intros W A. exact (conj (proj1 A) (lower_landing _ _ _ W A)). Qed.
Theorem drop_walk d r u h K R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> rapid d -> h<u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[gapAt d r u h],None,None)] R
    (afterLean d r u h) (behindLean d r u h K R).
Proof.
 intros P x V A J Old Pay B Band X G.
 destruct (short_gap d r u h V A J B) as [H F].
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (gapAt d r u h) [] None None [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T,F. rewrite L,T in W. fold x in W,F.
 assert (Z0:(0<=x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 specialize (W Z0 Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,behindLean,passGaps,saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
