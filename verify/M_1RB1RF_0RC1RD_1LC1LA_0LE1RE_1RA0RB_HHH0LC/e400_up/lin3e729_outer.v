From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e550_first lin3e565_seed lin3e565_tail lin3e570_row lin3e573_guard lin3e584_plan lin3e584_row lin3e601_four lin3e641_early lin3e641_seed lin3e642_call lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_initial lin3e650_pair lin3e650_root lin3e653_find lin3e653_site lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock lin3e695_turn lin3e729_caller lin3e729_inner lin3e729_ready lin3e729_row lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first.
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
From L3 Require Import lin3e644_transfer lin3e647_price lin3e641_seed.
Local Open Scope nat_scope.
Local Transparent lin3e644_row.rowFacts lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e565_tail lin3e550_first.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e573_guard lin3e601_four lin3e641_early.
Local Open Scope nat_scope.
Local Opaque rowFund profile amount rowIn lin3e437_six.secondD.
From L3 Require Import lin3e650_pair lin3e647_price lin3e648_initial.
Local Open Scope nat_scope.
Local Transparent frameRows.
Local Opaque rowPrice firstPrice visits_left thirdLength.
Local Open Scope nat_scope.
Local Opaque hasLimit rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_find lin3e653_start lin3e653_site.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped hasLimit lin3e636_ports.visits present.
Local Opaque stamp limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY fourthAge.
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
From L3 Require Import lin3e20_zone lin3e695_turn lin3e729_caller lin3e729_row.
Local Open Scope nat_scope.
Local Opaque wrapRow returnFields runsZ.
From L3 Require Import lin3e729_ready lin3e729_inner.
Local Open Scope nat_scope.
Definition fourthWrap k T :=
 wrapRow (profile k 0) (amount k 0) (fourthAge k) (thirdLength (horizonY k)) T.
Definition baseRear k w R :=
 thirdWrap k (fourthWrap k (runsZ (Pnx (dP (profile k 0))) w R)).
Theorem frame_wrap n a R w c :
 let k:=level n in let D:=frameRows k in let m:=thirdLength (fourthAge k) in
 let d:=profile k 1 in let r:=amount k 1 in
 k=a+7 -> baseTests firstTest k -> callerState n D d r R m w c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (baseRear k w R) dst.
Proof.
 intros k D m d r E [Early Pay] Start. assert (K:7<=k) by lia.
 set (x:=horizonX k). set (y:=horizonY k). set (u:=fourthAge k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 pose proof (proj2 (third_room k a x y E X Y)) as T.
 change (visits_left (S a)<=thirdLength y) in T.
 pose proof (proj1 (initial_rules k a 5 E)) as V.
 pose proof (fourth_limit n a x y E X Y) as H.
 pose proof (left_enough (S a)) as L.
 pose proof (provision_bounds k 0 _ _ K (proj1 (fourth_facts k a E)) (proj1 V)) as G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength y)) as P.
 change (priceStop (profile k 0) (amount k 0) (thirdLength y) u) in P.
 destruct (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) T G V H P) as (B & Small).
 pose proof (third_tail x ltac:(pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X)));lia)) as R0.
 assert (Y0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);change (visits_left (S a)<=(y-9)/4) in T;lia).
 pose proof (third_tail y Y0) as Ty.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _)) as A.
 assert (Walk:walkingVisits (dP (profile k 0)) (rowIn (profile k 0) (amount k 0)) (thirdLength y)
   (callerState n (prefix2 k) (profile k 0) (amount k 0))).
 { refine (walking_clock n (prefix2 k) _ _ _ x K X _ _).
   - change (thirdDate (thirdDate (thirdLength y))<=x).
     pose proof (proj1 (proj2 Y)). unfold thirdDate in *. lia.
   - split.
     + intros i I. change (i<=thirdDate (thirdLength y)) in I.
       exact (link_paid _ _ _ (A 0 ltac:(lia)) i (Nat.le_trans _ _ _ I (Nat.le_trans _ _ _ (proj1 Ty) (proj1 (proj2 Y))))).
     + exact (conj (link_paid _ _ _ (A 1 ltac:(lia))) I). }
 assert (Fund:forall i,thirdDate (thirdLength u)<=i<u -> rowFund (profile k 0) (amount k 0) i).
 { intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))). }
 destruct (return_caller n (prefix2 k) (profile k 0) (amount k 0) u d r R w c ltac:(lia)
    Small Fund Start) as (v & z & Run & End & Out).
 destruct (roll_row _ _ _ 3 u (thirdLength y) R z v w (clock_flexible _ _ _ _) Walk
    (proj1 P) (ready_higher k 0 _ (S a) _ _ K ltac:(lia) (fourth_facts k a E) ltac:(auto))
    Pay End Out) as (mid & Move & At).
 destruct (third_wrap n _ _ K Early At) as (dst & Last & Done).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Move Last)) Done).
Qed.
