From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e257_forget lin3e38_lvl lin3e39_inst lin3e41_tow lin3e551_read lin3e565_seed lin3e565_tail lin3e570_row lin3e627_cost lin3e636_ports lin3e640_quiet lin3e647_cut lin3e647_price lin3e650_last lin3e650_root lin3e653_site lin3e654_focus lin3r_rules.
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
From L3 Require Import lin3e39_inst.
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
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e551_read.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e257_forget lin3e636_ports.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn visits lin3e637_credit.readyChild lin3e636_base.clockState.
From L3 Require Import lin3e38_lvl.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize visits lin3e637_credit.readyChild lin3e584_row.profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState shifted lin3e635_stream.beside.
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
From L3 Require Import lin3e565_seed lin3e647_cut lin3e647_price.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund capped rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e627_cost lin3e565_tail lin3e39_inst.
Local Open Scope nat_scope.
Local Transparent rowFund capped rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lamT kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e650_last.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
From L3 Require Import lin3e647_price.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left thirdLength.
Local Open Scope nat_scope.
Local Opaque hasLimit rowFund capped lin3e636_base.clockState firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_site lin3e640_quiet.
Local Open Scope nat_scope.
Local Transparent capped hasLimit visits present.
Local Opaque stamp lin3e653_find.limitAt lin3e653_find.lostAt firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY fourthAge.
From L3 Require Import lin3e654_focus.
Local Open Scope nat_scope.
Local Opaque pinned present.
Definition tracked n s i Q d r m A :=
 capped n i Q d r m A /\ returns n s d r m A.
Theorem narrow n s i Q d r m A h u :
 7<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timed (S i) Q ->
 tracked n s i Q d r m A -> rowRules d r h -> priceStop d r m u ->
 0<u -> (dlo d<=r)%Z ->
 tracked n (update s (S i) d r m u) i Q d r u A.
Proof.
 intros K P L T [V O] (D & Pos & _ & _ & Land) (U & E & B) N Low.
 assert (J:u<m -> failsPrice d r u /\ landsUntil d r u).
 { intro I. assert (F:failsPrice d r u).
   { split;[exact D|]. split;[exact Pos|]. split;[exact N|].
     split;[exact (conj Low (B (u-1) ltac:(lia)))|lia]. }
   exact (conj F (Land _ F)). }
 split;[|exact (pin_change n d r i Q m u s A K P L T V O U J)].
 destruct (Nat.eq_dec u m) as [->|Y];[exact V|].
 destruct (J ltac:(lia)) as [F W]. exact (first_cut _ _ _ _ _ _ _ u (proj1 V) ltac:(lia) F W).
Qed.
Lemma pin_residual n s d r A m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> returns n s d r m A ->
 j<=m<=j+3 -> (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst,c -[tm]->+ dst /\ pinned n s R dst.
Proof.
 intros Flat Stop J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exact (Stop _ _ _ H P).
 - destruct (quiet_steps d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & _).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (mid & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   destruct (Stop _ _ _ Next End) as (dst & Path & Out).
   exists dst. exact (conj (progress_trans _ _ _ _ Move Path) Out).
Qed.
Lemma pin_caller n s ds d r m f y :
 let j:=thirdLength m in
 9<=m -> hasLimit n ds d r m ->
 returns n s d r m (callerState n ds d r) ->
 (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 returns n s f y j (callerState n (ds++[(d,r)]) f y).
Proof.
 intros j M [V _] Stop F R w c (v & B & C & Y) _.
 destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & _).
 rewrite clock_snoc in B,Y.
 apply (pin_residual n s d r _ m (thirdDate j) R z c (proj1 V) Stop (third_tail m M) F P ltac:(rewrite E;reflexivity)).
 exists v. exact (conj B (conj H Y)).
Qed.
