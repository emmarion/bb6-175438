From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e550_first lin3e565_tail lin3e584_plan lin3e584_row lin3e617_path lin3e626_kind lin3e639_end lin3e640_stop lin3e642_call lin3e642_clock lin3e642_pay lin3e643_bridge lin3e649_law lin3e650_root lin3e653_site lin3e654_focus lin3e654_frame lin3e671_return lin3e695_turn lin3e729_inner lin3e729_law lin3e729_outer lin3e738_frame lin3e738_initial lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e584_row lin3e584_plan lin3e550_first lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Opaque profile altitude amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e639_end.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
From L3 Require Import lin3e640_stop lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque atTen lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ altitude nextKind nextSize lin3e637_depth.deepState.
From L3 Require Import lin3e642_pay lin3e642_clock lin3e642_call.
Local Open Scope nat_scope.
Local Opaque lin3e638_origin.postShort.
From L3 Require Import lin3e643_bridge.
Local Open Scope nat_scope.
Local Opaque at_frame frameRows.
Local Transparent at_frame lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque frameRows atTen.
Local Open Scope nat_scope.
Local Opaque lin3e644_row.rowFacts lin3e644_drive.depthTests.
From L3 Require Import lin3e639_end.
Local Open Scope nat_scope.
Local Transparent lin3e644_row.rowFacts lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e649_law lin3e565_tail lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund profile amount lin3e570_row.rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent frameRows.
Local Opaque lin3e570_row.rowPrice firstPrice visits_left thirdLength.
From L3 Require Import lin3e42_fast.
Local Open Scope nat_scope.
Local Opaque hasLimit lin3e570_row.rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_site.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped hasLimit lin3e636_ports.visits lin3e570_row.present.
Local Opaque stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY fourthAge.
From L3 Require Import lin3e654_focus.
Local Open Scope nat_scope.
Local Opaque pinned lin3e570_row.present.
From L3 Require Import lin3e654_frame.
Local Open Scope nat_scope.
Local Transparent profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input lin3e570_row.rowPrice lin3e570_row.rowFund firstPrice lin3e570_row.rowIn lin3e570_row.present pinned.
Local Open Scope nat_scope.
Local Opaque profile frameRows fourthSite.
Local Open Scope nat_scope.
Local Transparent lin3e638_origin.postShort at_frame.
From L3 Require Import lin3e729_law lin3e729_outer lin3e729_inner lin3e695_turn lin3e671_return lin3e738_initial lin3e738_frame lin3e640_stop.
Local Open Scope nat_scope.
Definition pricedEdge k bare j rho w R :=
 let d:=profile k 1 in let s:=nextKind (Swept bare) rho in
 let p:=nextSize (Swept bare) j (altitude k 1) rho in let q:=S (Pnx (dP d)) in
 exists digit v,digit<4 /\ 20<=p /\ payBand p q v /\
 suffix (nextKind s digit) (nextSize s p q digit)=den R 0inf /\ atTen d (amount k 1) 3 v w.
Theorem priced_frame n bare j rho c :
 let k:=level n in k=7 -> at_frame n bare j rho c -> baseTests firstTest k ->
 exists R w dst site mid,c -[tm]->+ dst /\ pricedEdge k bare j rho w R /\ preservedEdge k 0 w R /\ childExact k w /\
 dst -[tm]->+ site /\ pinned n (selected k) R site /\ dst -[tm]->* mid /\ beforeTwo n (baseRear k w R) mid.
Proof.
 intros k K (digit & H) Tests.
 destruct (first_price k ltac:(lia)) as (x & X & _).
 assert (M:clockAt (frameRows k) 10<=x).
 { rewrite K in X. exact (proj2 (proj2 (proj2 (proj2 (seven_clock _ x (frame_len k) X))) 10) (le_n _)). }
 destruct (initial_exact n (frameRows k) (profile k 1) (amount k 1) _ _ digit (k-1) c x ltac:(lia)
   X M (frame_ready k 0 10 K (left_enough 0)) (regA_PL k 5 ltac:(lia)) (regA_PL k 6 ltac:(lia))
   (fifth_last k 0 K) H) as (v & R & dst & w & Band & Tail & Move & End & Ten & Ch).
 assert (B:pricedEdge k bare j rho w R).
 { exists digit,v. exact (conj (proj1 (proj2 H)) (conj (proj1 (proj2 (proj1 (proj1 H)))) (conj Band (conj Tail Ten)))). }
 assert (Y:preservedEdge k 0 w R).
 { exists (nextKind (Swept bare) rho),(nextSize (Swept bare) j (altitude k 1) rho).
   exists digit,v. exact (conj (proj1 (proj2 H)) (conj Band (conj Tail Ten))). }
 destruct (pin_frame n 0 K) as (L & U & V).
 fold k in L,U,V. set (m:=thirdLength (fourthAge k)) in *.
 unfold selected. replace (k-7) with 0 by lia. fold m.
 change (clockAt (frameRows k) m<clockAt (frameRows k) 11) in U.
 pose proof (clock_strict _ _ _ (frame_len k) U).
 change (10<=m) in L. assert (M10:m=10) by lia. rewrite M10 in V.
 destruct (proj2 V R w dst End (proj1 Ten)) as (z & Z & P).
 assert (Start:callerState n (frameRows k) (profile k 1) (amount k 1) R m w dst).
 { rewrite M10. exact End. }
 destruct (frame_wrap n 0 R w dst K Tests Start) as (mid & Path & At).
 exists R,w,dst,z,mid. exact (conj Move (conj B (conj Y (conj Ch (conj Z (conj P (conj Path At))))))).
Qed.
