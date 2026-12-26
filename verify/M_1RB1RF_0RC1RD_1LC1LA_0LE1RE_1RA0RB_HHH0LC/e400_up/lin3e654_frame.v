From L3 Require lin3e221_loop lin3e550_first lin3e565_seed lin3e565_tail lin3e584_plan lin3e584_row lin3e617_path lin3e636_base lin3e639_end lin3e641_early lin3e641_seed lin3e642_call lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_initial lin3e649_deep lin3e650_last lin3e650_pair lin3e650_root lin3e651_due lin3e653_find lin3e653_site lin3e653_start lin3e654_keep lin3e654_pair.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e584_plan lin3e550_first.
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
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e636_base.
Local Open Scope nat_scope.
Local Opaque profile altitude amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e639_end.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild clockState.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e637_depth.deepState.
From L3 Require Import lin3e642_pay lin3e642_call.
Local Open Scope nat_scope.
Local Opaque lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e643_bridge.at_frame frameRows.
Local Transparent lin3e643_bridge.at_frame lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque frameRows lin3e640_stop.atTen.
From L3 Require Import lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque lin3e644_row.rowFacts lin3e644_drive.depthTests.
From L3 Require Import lin3e644_transfer lin3e647_price lin3e641_seed lin3e639_end.
Local Open Scope nat_scope.
Local Transparent lin3e644_row.rowFacts lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e649_deep lin3e565_tail lin3e550_first lin3e636_base.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e650_last lin3e641_early.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund profile amount lin3e570_row.rowIn lin3e437_six.secondD.
From L3 Require Import lin3e650_pair lin3e647_price lin3e648_initial.
Local Open Scope nat_scope.
Local Transparent frameRows.
Local Opaque lin3e570_row.rowPrice firstPrice visits_left thirdLength.
From L3 Require Import lin3e651_due.
Local Open Scope nat_scope.
Local Opaque hasLimit lin3e570_row.rowFund lin3e647_cut.capped clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_find lin3e653_start lin3e653_site.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped hasLimit lin3e636_ports.visits lin3e570_row.present.
Local Opaque stamp limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY fourthAge.
Local Open Scope nat_scope.
Local Opaque lin3e654_focus.pinned lin3e570_row.present.
From L3 Require Import lin3e654_keep lin3e654_pair.
Local Open Scope nat_scope.
Local Transparent thirdLength.
Local Transparent frameRows lin3e654_focus.pinned.
Theorem pin_frame n a :
 let k:=level n in let D:=frameRows k in let m:=thirdLength (fourthAge k) in
 let d:=profile k 1 in let r:=amount k 1 in
 k=a+7 -> visits_left a<=m /\ clockAt D m<lin3e639_end.atDepth D a 11 /\
 tracked n (fourthSite k) 3 (visitDate D) d r m (callerState n D d r).
Proof.
 intros k D m d r E. assert (K:7<=k) by lia.
 set (x:=horizonX k). set (y:=horizonY k). set (u:=fourthAge k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 pose proof (proj2 (third_room k a x y E X Y)) as T.
 change (visits_left (S a)<=thirdLength y) in T.
 pose proof (proj1 (initial_rules k a 5 E)) as V.
 pose proof (pin_fourth n a E) as H.
 pose proof (left_enough (S a)) as L.
 pose proof (provision_bounds k 0 _ _ K (proj1 (fourth_facts k a E)) (proj1 V)) as G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength y)) as P.
 change (priceStop (profile k 0) (amount k 0) (thirdLength y) u) in P.
 pose proof (proj1 (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) T G V (proj1 H) P)) as B.
 destruct (frame_due k a x y u E X Y ltac:(lia) P) as [Clock Paid].
 pose proof (narrow n _ 2 (visitDate (prefix2 k)) (profile k 0) (amount k 0) _ _ 5 u K eq_refl eq_refl
   (before_shift (prefix2 k) ltac:(change (2<=3);lia)) H V P ltac:(lia) (proj1 G)) as W.
 split.
 - change (visits_left a<=thirdLength u). rewrite <-(shrink_left a) at 1.
   unfold thirdLength. apply Nat.Div0.div_le_mono;lia.
 - split;[exact (age_window k a x m E X Clock)|]. split.
   + refine (caller_limit n (prefix2 k) (profile k 0) (amount k 0) u d r x K X ltac:(lia) _ Paid (proj1 W) _).
     * change (thirdDate (thirdDate u)<=x).
       pose proof (proj1 P) as U. pose proof (proj1 (proj2 Y)).
       pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))).
       pose proof (third_tail x ltac:(lia)) as R.
       assert (I0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);change (u<=(y-9)/4) in U;lia).
       pose proof (third_tail y I0). unfold thirdDate in *. lia.
     * intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))).
   + refine (pin_caller n (fourthSite k) (prefix2 k) _ _ u d r ltac:(lia) (proj1 W) (proj2 W) _).
     intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))).
Qed.
