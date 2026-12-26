From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e437_six lin3e549_bounds lin3e550_first lin3e554_source lin3e569_track lin3e595_calls lin3e627_arrive lin3e627_cost lin3e627_root lin3e627_scan lin3e632_row lin3e650_root lin3e650_second lin3e653_site lin3e654_focus lin3e91_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e549_bounds lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e595_calls lin3e550_first.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e627_arrive.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e91_chain.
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
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
From L3 Require Import lin3e550_first.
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
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e627_scan lin3e627_cost lin3e627_root lin3e437_six lin3e554_source lin3e550_first lin3e595_calls.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e650_second.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowIn secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque lin3e570_row.rowPrice firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
From L3 Require Import lin3e632_row.
Local Open Scope nat_scope.
Local Opaque hasLimit lin3e570_row.rowFund lin3e647_cut.capped lin3e636_base.clockState firstLoss exactRow.
From L3 Require Import lin3e653_site.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped hasLimit lin3e636_ports.visits lin3e570_row.present.
Local Opaque stamp lin3e653_find.limitAt lin3e653_find.lostAt firstLoss exactRow lin3e653_start.horizonX lin3e653_start.horizonY fourthAge.
From L3 Require Import lin3e654_focus.
Local Open Scope nat_scope.
Local Opaque pinned lin3e570_row.rowList.
Local Transparent lin3e570_row.present stamp.
Lemma pin_root n x :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 7<=k -> firstPrice k x -> returns n (Site 1 d r x) d r x (callerState n [] d r).
Proof.
 intros k d r K X.
 intros R w c (s & Head & C & Free) [P _].
 pose proof (no_caller _ _ _ _ _ _ _ C) as Eq.
 destruct (ledger_shape _ _ _ _ _ _ P) as (G & a & b & t & E & _). rewrite E in Eq.
 destruct (second_loss k x K X) as [F L].
 destruct (row_loss _ _ _ F L) as (j & J & _).
 pose proof (transfer_root k x s 0 _ _ _ K Head
   (lin3e595_calls.regular_limit k x _ K X (le_n _)) (here _ _ _)) as H.
 rewrite Eq in H.
 rewrite <-(second_input k) in H.
 destruct (depth_cut n (Fb1R (S n)) (callDate x) 0 (secondD k) (initialUpper k) x j G a b t R s c H J Free)
    as (hit & Path & Out).
 destruct (full_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ F J Out) as (dst & Move & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Move)|].
 refine (pin_exact n (secondD k) (initialUpper k) 1 (callDate x) x j G a b t R dst K
    eq_refl eq_refl _ F L J End).
 unfold stamp,offset,callDate. change (4^1) with 4. change (if 1 <? 5 then 0 else 512) with 0. lia.
Qed.
