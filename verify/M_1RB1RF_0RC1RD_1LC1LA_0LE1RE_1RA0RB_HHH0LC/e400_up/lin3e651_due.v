From L3 Require lin3e41_tow lin3e550_first lin3e565_seed lin3e565_tail lin3e570_row lin3e573_guard lin3e583_block lin3e584_plan lin3e584_row lin3e597_cut lin3e601_four lin3e617_path lin3e642_call lin3e647_price lin3e648_initial.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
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
Local Open Scope nat_scope.
Local Opaque clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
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
Local Opaque profile altitude amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits lin3e637_credit.readyChild.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e637_depth.deepState.
From L3 Require Import lin3e642_call.
Local Open Scope nat_scope.
Local Opaque frameRows.
Local Open Scope nat_scope.
Local Opaque frameRows lin3e640_stop.atTen.
From L3 Require Import lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque lin3e644_row.rowFacts lin3e644_drive.depthTests.
From L3 Require Import lin3e647_price.
Local Open Scope nat_scope.
Local Transparent lin3e644_row.rowFacts lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e597_cut lin3e565_tail lin3e550_first.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e573_guard lin3e601_four lin3e583_block.
Local Open Scope nat_scope.
Local Opaque rowFund profile amount rowIn lin3e437_six.secondD.
From L3 Require Import lin3e647_price lin3e648_initial.
Local Open Scope nat_scope.
Local Transparent frameRows.
Local Opaque rowPrice firstPrice lin3e642_pay.visits_left thirdLength.
Lemma price_due d r u :
 rowRules d r 5 -> (forall i,i<u -> (rowPrice d r i<=dM d)%Z) ->
 forall j,thirdDate j<=u -> routePaid d r j.
Proof.
 intros (_ & _ & F & G & _) B j J.
 apply (G j). intros i I. apply F,B. unfold thirdDate in J. lia.
Qed.
Lemma frame_due k a x y u :
 let d:=profile k 0 in let r:=amount k 0 in let j:=thirdLength u in
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 9<=u -> priceStop d r (thirdLength y) u ->
 clockAt (frameRows k) j<=x /\ due (frameRows k) j.
Proof.
 intros d r j E X Y H [U [_ P]].
 assert (K:7<=k) by lia.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _)) as A.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (third_tail x ltac:(lia)) as R.
 pose proof (proj1 (proj2 Y)) as T.
 pose proof (third_tail u H) as J. fold j in J.
 assert (I0:9<=y).
 { pose proof (Nat.Div0.mul_div_le (y-9) 4).
   change (u<=(y-9)/4) in U. lia. }
 pose proof (third_tail y I0) as Z0.
 unfold frameRows. cbn [clockAt due]. split.
 - unfold thirdDate in *. lia.
 - split.
   + intros i I. apply (link_paid _ _ _ (A 0 ltac:(lia)) i).
     change (i<=thirdLength x). unfold thirdDate in *. lia.
   + split.
     * intros i I. apply (link_paid _ _ _ (A 1 ltac:(lia)) i).
       change (i<=thirdLength y). lia.
     * split;[|exact I]. intros i I.
       apply (price_due d r u (proj1 (initial_rules k a 5 E)) P).
       unfold thirdDate in *. lia.
Qed.
