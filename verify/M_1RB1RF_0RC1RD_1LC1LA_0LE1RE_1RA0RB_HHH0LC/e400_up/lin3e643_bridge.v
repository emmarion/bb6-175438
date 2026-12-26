From L3 Require lin3e221_loop lin3e584_plan lin3e584_row lin3e626_kind lin3e638_blank lin3e638_origin lin3e642_call lin3e642_pay lin3e643_chain lin3e643_named lin3e91_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e584_row lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e91_chain.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Opaque profile altitude amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e638_origin.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e637_credit.readyChild profile.
Local Opaque lin3e640_stop.atTen lin3e640_stop.lastPrices.
From L3 Require Import lin3e638_blank.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Opaque lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ altitude nextKind nextSize lin3e637_depth.deepState.
From L3 Require Import lin3e642_pay lin3e642_call lin3e643_chain lin3e643_named.
Local Open Scope nat_scope.
Local Opaque postShort.
Lemma frame_len k : length (frameRows k)=3.
Proof. reflexivity. Qed.
Local Opaque frameRows.
Local Transparent postShort.
Lemma restore_frame n D d r s p rho b c a :
 let k:=level n in k=a+7 -> length D=3 ->
 postShort n D d r s p rho b c ->
 postShort n (frameRows k) d r s p rho b c.
Proof.
 intros k E L (B & H & R & v & t & T & Pay & S0 & State).
 split;[exact B|]. split;[exact H|]. exists R,v,t.
 refine (conj T (conj Pay (conj S0 _))).
 assert (J:3<=visits_left a) by (pose proof (left_enough a);lia).
 exact (identify_pending n (Fb1R (S n)) R D _ _ _ _ c (frameRows k)
    State (eq_trans L (eq_sym (frame_len k))) (frame_named k ltac:(lia)) (frame_ready k a 3 E J)).
Qed.
Local Opaque postShort.
Definition at_frame n bare j rho c :=
 let k:=level n in let s:=nextKind (Swept bare) rho in
 let p:=nextSize (Swept bare) j (altitude k 1) rho in
 exists digit,postShort n (frameRows k) (profile k 1) (amount k 1) s p digit (k-1) c.
Theorem named_entry n bare j rho c a :
 level n=a+7 -> clockPath n bare j rho c -> at_frame n bare j rho c.
Proof.
 intros E (D & digit & Len & _ & H & _).
 exists digit. exact (restore_frame _ _ _ _ _ _ _ _ _ a E Len H).
Qed.
