From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e38_lvl lin3e38_sz lin3e39_inst lin3e41_tow lin3e42_fast lin3e569_track lin3e570_row lin3e627_cost lin3e632_row lin3e636_cut lin3e636_ports lin3e647_cut lin3e653_find lin3e653_site lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e91_chain.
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
From L3 Require Import lin3e41_tow lin3e42_fast.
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
From L3 Require Import lin3e91_chain.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e569_track.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e636_ports.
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
From L3 Require Import lin3e647_cut.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund capped rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e627_cost lin3e39_inst.
Local Open Scope nat_scope.
Local Transparent rowFund capped rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lamT kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left lin3e565_tail.thirdLength.
From L3 Require Import lin3e632_row lin3e38_sz lin3e42_fast.
Local Open Scope nat_scope.
Local Opaque rowFund capped lin3e636_base.clockState firstLoss exactRow.
From L3 Require Import lin3e653_find lin3e653_site lin3e636_cut.
Local Open Scope nat_scope.
Local Transparent capped visits present.
Local Opaque stamp limitAt lostAt firstLoss exactRow lin3e653_start.horizonX lin3e653_start.horizonY fourthAge.
Definition pinned n (s:site) R dst :=
 let d:=row s in let r:=initial s in let u:=age s in let j:=marker s in
 dP d=PL (level n) (S (tier s)) /\ dlam d=lamT (tier s) /\ RegSz (dP d) /\
 failsPrice d r u /\ landsUntil d r u /\ firstLoss d r u j /\
 exists G a b t,exactRow n (Fb1R (S n)) (date s) (tier s) d r u j G a b t R dst.
Definition returns n s d r m (A:visitState) :=
 forall R w c,A R m w c -> present d r m w ->
 exists dst,c -[tm]->+ dst /\ pinned n s R dst.
Lemma pin_exact n d r i Q u j G a b t R dst :
 7<=level n -> dP d=PL (level n) (S i) -> dlam d=lamT i -> Q=stamp i u ->
 failsPrice d r u -> landsUntil d r u -> firstLoss d r u j ->
 exactRow n (Fb1R (S n)) Q i d r u j G a b t R dst ->
 pinned n (Site i d r u) R dst.
Proof.
 intros K P L E F B J T. unfold pinned,marker,date. cbn [row tier initial age].
 rewrite (lost_eq _ _ _ _ J),<-E. split;[exact P|]. split;[exact L|].
 split;[rewrite P;exact (proj1 (regA_PL (level n) (S i) ltac:(lia)))|].
 split;[exact F|]. split;[exact B|]. split;[exact J|]. exists G,a,b,t. exact T.
Qed.
Lemma pin_change n d r i Q m u s A :
 7<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timed (S i) Q ->
 capped n i Q d r m A -> returns n s d r m A ->
 u<=m -> (u<m -> failsPrice d r u /\ landsUntil d r u) ->
 returns n (update s (S i) d r m u) d r u A.
Proof.
 intros K P L T V O U H. unfold update.
 destruct (Nat.ltb_spec u m) as [B|B].
 - destruct (H B) as [F Y]. intros R w c S0 [Z0 _].
   destruct (ledger_shape _ _ _ _ _ _ Z0) as (G & a & b & t & W & _). subst w.
   destruct (visit_cutoff n i Q A m d r u G a b t R c (proj1 V) B S0 F Y)
     as (j & (J & dst & Run & End) & _).
   exists dst. split;[exact Run|]. exact (pin_exact _ _ _ _ _ _ _ _ _ _ _ _ _ K P L (stamp_eq _ _ u T) F Y J End).
 - assert (u=m) by lia. subst u. exact O.
Qed.
