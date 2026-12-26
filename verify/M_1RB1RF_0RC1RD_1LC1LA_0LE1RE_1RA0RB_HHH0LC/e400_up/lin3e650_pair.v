From L3 Require lin3e221_loop lin3e41_fin lin3e437_six lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e566_law lin3e570_row lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e584_plan lin3e584_row lin3e596_link lin3e597_cut lin3e597_fund lin3e601_four lin3e617_path lin3e641_early lin3e642_call lin3e642_pay lin3e647_cut lin3e650_last lin3e650_root lin3e650_third.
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
Local Opaque profile altitude amount lin3e583_four.initialBill.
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
Local Opaque frameRows.
Local Open Scope nat_scope.
Local Opaque frameRows lin3e640_stop.atTen.
From L3 Require Import lin3e565_seed lin3e647_cut.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque rowFund capped rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e596_link lin3e566_law lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e550_first.
Local Open Scope nat_scope.
Local Transparent rowFund capped rowPrice lin3e573_order.capital clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e650_third lin3e650_last lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth.
Local Open Scope nat_scope.
Local Opaque rowFund profile amount rowIn secondD.
Definition prefix1 k : chain := [(secondD k,initialUpper k)].
Definition prefix2 k : chain := prefix1 k++[(desc (thirdData k 0),base (thirdData k 0))].
Lemma third_limit n x y :
 let k:=level n in
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 hasLimit n (prefix1 k) (desc (thirdData k 0)) (base (thirdData k 0)) y.
Proof.
 intros k K X Y. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 change (hasLimit n (prefix1 k) (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) y).
 rewrite (start_regular k x ltac:(lia) X).
 assert (V:hasLimit n (prefix1 k) (d4K k 0 0 0) (thirdValue k 0) (thirdLength x)).
 { refine (caller_limit n [] (secondD k) (initialUpper k) x (d4K k 0 0 0) (thirdValue k 0) x K X ltac:(lia)
     (le_n x) _ (root_limit _ _ K X) _).
   - exact (conj (link_paid _ _ _ A) I).
   - intros i H. exact (regular_paid3 k x i ltac:(lia) X (proj2 H)). }
 destruct (Nat.eq_dec y (thirdLength x)) as [->|N];[exact V|].
 assert (H:y<thirdLength x) by (pose proof (proj1 (proj2 Y));lia).
 destruct (third_loss k x y K X Y H) as [F G].
 exact (first_cut _ _ _ _ _ _ _ y (proj1 V) H F G).
Qed.
Theorem fourth_limit n a x y :
 let k:=level n in
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 hasLimit n (prefix2 k) (profile k 0) (amount k 0) (thirdLength y).
Proof.
 intros k E X Y. assert (K:7<=k) by lia.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _)) as A.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (third_tail x ltac:(lia)) as R.
 pose proof (proj1 (proj2 Y)) as U.
 pose proof (proj2 (third_room k a x y E X Y)) as W.
 change (visits_left (S a)<=thirdLength y) in W. pose proof (left_enough (S a)) as Min.
 assert (Z0:9<=y) by (unfold thirdLength in W;pose proof (Nat.Div0.mul_div_le (y-9) 4);lia).
 pose proof (third_tail y Z0) as T.
 refine (caller_limit n (prefix1 k) (desc (thirdData k 0)) (base (thirdData k 0)) y (profile k 0) (amount k 0) x
    K X Z0 _ _ (third_limit n x y K X Y) _).
 - change (thirdDate y<=x). unfold thirdDate in *. lia.
 - split.
   + intros i H. change (i<=thirdDate (thirdLength y)) in H.
     exact (link_paid _ _ _ (A 0 ltac:(lia)) i (Nat.le_trans _ _ _ H (Nat.le_trans _ _ _ (proj1 T) U))).
   + exact (conj (link_paid _ _ _ (A 1 ltac:(lia))) I).
 - intros i L.
   change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)).
Qed.
