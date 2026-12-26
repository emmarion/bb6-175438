From L3 Require lin3e20_zone lin3e437_six lin3e514_deficit lin3e522_land lin3e550_first lin3e554_source lin3e555_age lin3e566_law lin3e570_block lin3e570_row lin3e573_order lin3e596_link lin3e596_marker lin3e596_price lin3e627_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e514_deficit lin3e555_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e550_first.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude.
From L3 Require Import lin3e573_order.
Local Open Scope nat_scope.
Local Opaque rowFund rowPrice capital lin3e584_row.profile.
From L3 Require Import lin3e570_block lin3e627_cost lin3e596_link lin3e596_price lin3e596_marker lin3e566_law lin3e437_six lin3e522_land lin3e554_source lin3e550_first.
Local Open Scope nat_scope.
Local Transparent rowIn rowFund rowPrice capital.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper lin3e554_guard.upperValue.
Lemma second_input k :
 rowIn (secondD k) (initialUpper k)=ageBase k.
Proof. unfold rowIn,ageBase. rewrite scale3_here,offset3_here. reflexivity. Qed.
Lemma second_loss k x :
 let d:=secondD k in let r:=initialUpper k in
 7<=k -> firstPrice k x -> failsPrice d r x /\ landsUntil d r x.
Proof.
 intros d r K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (regular_paid3 k x (x-1) ltac:(lia) X ltac:(lia)) as F.
 destruct (first_band k ltac:(lia)) as [U V].
 split.
 - split;[exact (proj1 (proj1 F))|]. split.
   + unfold capital,d. rewrite scale3_here,offset3_here. exact V.
   + split;[lia|]. split;[exact (conj U (proj2 (price_bounds _ _ _ F)))|].
     unfold rowPrice,d. rewrite scale3_here,offset3_here.
     apply Z.nle_gt. intro A.
     exact (Nat.lt_irrefl x (proj1 (X x) (proj1 (regular_prices k x (x/2) ltac:(lia)) A))).
 - intros i I. unfold valueAt,d. rewrite scale3_here,offset3_here. intro B.
   apply (proj2 (upper_land_iff (upstairs k) _ ltac:(unfold upstairs,Pnx;lia))).
   exact (proj1 (proj2 (proj2 (marker_iff k x i ltac:(lia) I) B))).
Qed.
