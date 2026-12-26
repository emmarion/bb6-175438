From L3 Require lin3e15_ucls lin3e39_inst lin3e40_w4 lin3e41_fin lin3e41_tow lin3e530_ledger lin3e550_first lin3e565_tail lin3e566_law lin3e569_scan lin3e570_block lin3e597_cut lin3e597_fund lin3e597_order lin3e597_permit lin3e627_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e550_first.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill.
From L3 Require Import lin3e530_ledger.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e570_block lin3e40_w4 lin3e627_cost lin3e566_law lin3e597_fund lin3e597_order lin3e597_cut lin3e597_permit lin3e569_scan lin3e565_tail lin3e41_fin lin3e39_inst lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital.
Local Opaque lamT kapT thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Lemma third_loss k x y :
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in
 7<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x ->
 failsPrice d r y /\ landsUntil d r y.
Proof.
 intros d r K X Y T. destruct Y as (L & U & H).
 pose proof (proj2 (fund_regular k x y (y-1) ltac:(lia) X (conj L (conj U H)) ltac:(lia)) ltac:(lia)) as F.
 destruct (band_regular k x ltac:(lia) X) as [[Lo _] V].
 split.
 - split;[exact (proj1 (proj1 F))|]. split;[exact V|]. split;[lia|].
   split;[exact (conj Lo (proj2 (price_bounds _ _ _ F)))|].
   apply Z.nle_gt. intro A. apply (Nat.lt_irrefl y). apply (proj1 (H _ T)).
   apply (proj2 (priced_regular k x y ltac:(lia) X T)).
   rewrite <-(at_regular k x y _ ltac:(lia) X T). exact A.
 - intros i I.
   change ((lo4K k<=passAt (lamT 2) (kapT k 2) r y i<=M4K k)%Z ->
     lin3e15_ucls.LandG (dcl d) (dP d) (Z.to_N (passAt (lamT 2) (kapT k 2) r y i))).
   unfold r. rewrite (at_regular k x y i ltac:(lia) X T). intro B.
   exact (proj2 (individual_land _ _ (admt_regular k x y i ltac:(lia) X T
     ltac:(pose proof (Nat.Div0.mul_div_le y 2);lia) B))).
Qed.
