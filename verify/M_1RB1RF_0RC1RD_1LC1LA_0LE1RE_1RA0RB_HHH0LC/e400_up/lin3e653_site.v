From L3 Require lin3e41_fin lin3e41_tow lin3e437_six lin3e549_bounds lin3e554_source lin3e565_tail lin3e566_law lin3e584_plan lin3e584_row lin3e617_path lin3e626_clock lin3e634_seed lin3e636_base lin3e653_find lin3e653_start.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e549_bounds lin3e617_path lin3e626_clock.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e584_row lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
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
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
Local Open Scope nat_scope.
Local Transparent clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e643_bridge.at_frame lin3e642_call.frameRows.
Local Transparent lin3e643_bridge.at_frame lin3e638_origin.postShort.
Local Open Scope nat_scope.
Local Opaque lin3e642_call.frameRows lin3e640_stop.atTen.
Local Open Scope nat_scope.
Local Transparent lin3e637_depth.horizon lin3e637_depth.deepState.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital profile.
From L3 Require Import lin3e566_law lin3e437_six lin3e565_tail lin3e41_fin lin3e554_source lin3e636_base.
Local Open Scope nat_scope.
Local Transparent lin3e570_row.rowFund lin3e647_cut.capped lin3e570_row.rowPrice lin3e573_order.capital clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund profile amount lin3e570_row.rowIn secondD.
Local Open Scope nat_scope.
Local Transparent lin3e642_call.frameRows.
Local Opaque lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowFund lin3e647_cut.capped clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
From L3 Require Import lin3e653_find lin3e653_start.
Local Open Scope nat_scope.
Local Opaque limitAt horizonX horizonY.
Definition offset i := if i <? 5 then 0 else 512.
Definition stamp i u := 4^i*(u+4)-offset i-5.
Definition timed i (Q:nat->nat) :=
 forall u,Q u+5+offset i=4^i*(u+4).
Lemma stamp_eq i Q u : timed i Q -> Q u=stamp i u.
Proof. intro H. unfold stamp. specialize (H u). lia. Qed.
Lemma before_shift ds : length ds<=3 -> timed (S (length ds)) (visitDate ds).
Proof.
 intros L u. unfold visitDate,callDate,offset.
 rewrite (proj2 (Nat.ltb_lt (S (length ds)) 5) ltac:(lia)),Nat.pow_succ_r'.
 pose proof (caller_clock ds (S u)) as T.
 replace (S u+3) with (u+4) in T by lia.
 rewrite <-Nat.mul_assoc,<-T.
 assert (1<=clockAt ds (S u)) by
    (pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia));nia).
 lia.
Qed.
Definition stride z := if z =? 1 then 3 else 5.
Record site := Site { tier:nat; row:ldat; initial:Z; age:nat }.
Definition update (s:site) i d r m u :=
 if u <? m then Site i d r u else s.
Definition lowerSite k :=
 let x:=horizonX k in let y:=horizonY k in
 update (Site 1 (secondD k) (initialUpper k) x) 2 (d4K k 0 0 0) (thirdValue k 0)
    (thirdLength x) y.
Definition fourthAge k := limitAt (profile k 0) (amount k 0) (thirdLength (horizonY k)).
Definition fourthSite k :=
 update (lowerSite k) 3 (profile k 0) (amount k 0) (thirdLength (horizonY k)) (fourthAge k).
Fixpoint locate k z b r m s {struct b} :=
 match b with
 | 0=>s
 | S a=>
   let d:=profile k z in let h:=stride z in let u:=limitAt d r m in
   locate k (S z) a (next_input d r h) ((u-h-4)/4) (update s (3+z) d r m u)
 end.
Definition selected k := locate k 1 (k-7) (amount k 1) (thirdLength (fourthAge k)) (fourthSite k).
Definition marker s := lostAt (row s) (initial s) (age s).
Definition date s := stamp (tier s) (age s).
