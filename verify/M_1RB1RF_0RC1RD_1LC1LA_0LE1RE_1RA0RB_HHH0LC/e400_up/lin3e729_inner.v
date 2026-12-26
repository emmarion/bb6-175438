From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e41_fin lin3e41_tow lin3e437_six lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e584_plan lin3e584_row lin3e596_link lin3e597_fund lin3e601_four lin3e617_path lin3e641_early lin3e642_call lin3e642_pay lin3e650_pair lin3e650_root lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock lin3e695_turn lin3e729_caller lin3e729_ready lin3e729_row lin3r_rules.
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
From L3 Require Import lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e572_step.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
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
Local Opaque profile altitude amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState lin3e636_ports.shifted lin3e635_stream.beside.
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
Local Open Scope nat_scope.
Local Transparent lin3e644_row.rowFacts lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e550_first.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth.
Local Open Scope nat_scope.
Local Opaque rowFund profile amount rowIn secondD.
From L3 Require Import lin3e650_pair.
Local Open Scope nat_scope.
Local Transparent frameRows.
Local Opaque rowPrice firstPrice visits_left thirdLength.
Local Open Scope nat_scope.
Local Opaque hasLimit rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_start.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped hasLimit lin3e636_ports.visits present.
Local Opaque lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent profile lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e634_seed.next_input rowPrice rowFund firstPrice rowIn present.
Local Open Scope nat_scope.
Local Opaque profile.
From L3 Require Import lin3e666_tail.
Local Open Scope nat_scope.
Local Opaque lin3e664_head.pays present flexible.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Opaque profile rowFund.
Local Open Scope nat_scope.
From L3 Require Import lin3e671_return lin3e674_clock.
Local Open Scope nat_scope.
Local Opaque walkingVisits.
From L3 Require Import lin3e695_turn lin3e729_caller lin3e729_row.
Local Open Scope nat_scope.
Local Opaque wrapRow returnFields lin3e20_zone.runsZ.
From L3 Require Import lin3e729_ready.
Local Open Scope nat_scope.
Definition thirdWrap k T :=
 wrapRow (desc (thirdData k 0)) (base (thirdData k 0)) (horizonY k) (thirdLength (horizonX k)) T.
Definition beforeTwo n T c :=
 let k:=level n in let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 exists z,callerState n [] d r T x z c /\ returnedRow d r x z [].
Theorem third_wrap n R c :
 let k:=level n in let x:=horizonX k in let y:=horizonY k in
 7<=k -> lowerTests firstTest k ->
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength y) [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (thirdWrap k R) dst.
Proof.
 intros k x y K Pay Start.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 fold x y in X,Y.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 pose proof (root_limit n x K X) as V.
 pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as W.
 change (visits_left (S (k-7))<=thirdLength y) in W. pose proof (left_enough (S (k-7))).
 assert (Z0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (S (k-7))<=(y-9)/4) in W;lia).
 set (d:=desc (thirdData k 0)). set (r:=base (thirdData k 0)).
 assert (F:forall i,thirdDate (thirdLength y)<=i<y -> rowFund d r i).
 { intros i L. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   pose proof (proj1 (proj2 Y)). exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)). }
 destruct (return_caller n (prefix1 k) d r y (profile k 0) (amount k 0) R [] c Z0 (third_limit n x y K X Y) F Start)
    as (v & z & Path & S0 & Row).
 assert (D:due ([]++[(secondD k,initialUpper k)]) (thirdLength x)) by exact (conj (link_paid _ _ _ A) I).
 assert (Walk:walkingVisits (dP d) (rowIn d r) (thirdLength x) (callerState n (prefix1 k) d r)).
 { refine (walking_clock n ([]++[(secondD k,initialUpper k)]) _ _ _ x K X _ D).
   change (thirdDate (thirdLength x)<=x). exact (proj1 (third_tail x ltac:(lia))). }
 assert (OK:readyRow d r 2 y (thirdLength x) /\ firstTest d r 2 (thirdLength x) y).
 { change (readyRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 y (thirdLength x) /\
    firstTest (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 (thirdLength x) y).
   rewrite (start_regular k x ltac:(lia) X). exact (conj (ready_third k x y K X Y) Pay). }
 destruct (roll_row _ d r 2 y (thirdLength x) R z v [] (clock_flexible _ _ _ _) Walk
    (proj1 (proj2 Y)) (proj1 OK) (proj2 OK) S0 Row) as (mid & Run & Out).
 change (callerState n (prefix1 k) d r (thirdWrap k R) (thirdLength x) [] mid) in Out.
 destruct (return_caller n [] _ _ x d r _ [] mid ltac:(lia) V
    (fun i I=>regular_paid3 k x i ltac:(lia) X (proj2 I)) Out) as (dst & w & Move & End & Fields).
 exists dst. split;[exact (evstep_trans _ _ _ _ Path (evstep_trans _ _ _ _ Run Move))|].
 exists w. exact (conj End Fields).
Qed.
