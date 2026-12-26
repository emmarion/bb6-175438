From BusyCoq Require Individual62 TM.
From L3 Require lin3e257_forget lin3e41_tow lin3e551_read lin3e565_seed lin3e565_tail lin3e566_stream lin3e570_row lin3e636_ports lin3e650_last lin3e650_root lin3e729_quiet lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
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
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e551_read.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
From L3 Require Import lin3e257_forget lin3e636_ports.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn visits lin3e636_base.clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize visits lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent lin3e636_base.clockState shifted lin3e635_stream.beside.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize.
From L3 Require Import lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e565_tail.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e650_last.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Opaque rowPrice lin3e550_first.firstPrice thirdLength.
Local Open Scope nat_scope.
Local Opaque hasLimit rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped hasLimit visits present.
Local Opaque lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile.
Local Opaque lin3e634_seed.next_input rowPrice rowFund lin3e550_first.firstPrice rowIn present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
Local Open Scope nat_scope.
Local Opaque present.
From L3 Require Import lin3e257_forget lin3e566_stream lin3e650_last lin3e729_quiet.
Local Open Scope nat_scope.
Definition returnFields d r m :=
 let j:=thirdLength m in let h:=thirdDate j in
 advanceFields d r h (m-h) (h/2,rowGap d r j,None,None).
Definition returnedRow d r m z w :=
 present d r m z /\ visible z=returnFields d r m /\ tl z=w.
Lemma last_quiet A d r m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> j<=m<=j+3 ->
 (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst w,c -[tm]->* dst /\ A R m w dst /\ present d r m w /\
 visible w=advanceFields d r j (m-j) (visible z) /\ tl w=tl z.
Proof.
 intros Flat J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exists c,z. rewrite Nat.sub_diag. split;[apply evstep_refl|]. auto.
 - destruct (quiet_exact d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & G & E).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (mid & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   exists mid,w. exact (conj (progress_evstep _ _ _ Move) (conj Next (conj End (conj E G)))).
Qed.
Theorem return_caller n ds d r m f y R w c :
 let j:=thirdLength m in
 9<=m -> hasLimit n ds d r m ->
 (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 callerState n (ds++[(d,r)]) f y R j w c ->
 exists dst z,c -[tm]->* dst /\ callerState n ds d r R m z dst /\ returnedRow d r m z w.
Proof.
 intros j M [V _] F (v & B & C & Y).
 destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & T).
 rewrite clock_snoc in B,Y.
 assert (Q:callerState n ds d r R (thirdDate j) z c) by (exists v;exact (conj B (conj H Y))).
 destruct (last_quiet _ _ _ _ _ _ _ _ (proj1 V) (third_tail m M) F P
    ltac:(rewrite E;reflexivity) Q) as (dst & t & Path & End & S0 & Vis & Tail).
 rewrite E in Vis. exists dst,t. exact (conj Path (conj End (conj S0 (conj Vis (eq_trans Tail T))))).
Qed.
