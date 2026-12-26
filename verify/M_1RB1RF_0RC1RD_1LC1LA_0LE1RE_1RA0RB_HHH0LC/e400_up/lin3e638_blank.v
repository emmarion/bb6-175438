From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e584_plan lin3e584_row lin3e605_dispatch lin3e606_gate lin3e617_path lin3e623_request lin3e626_kind lin3e638_origin lin3e638_route lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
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
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e623_request lin3e605_dispatch.
Local Open Scope nat_scope.
Local Opaque profile altitude amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e638_origin.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e635_stream.parent_age lin3e636_ports.shiftedDate.
Local Opaque lin3e636_ports.visits lin3e637_credit.readyChild lin3e636_ports.shifted lin3e637_law.pairedKind lin3e637_law.pairedSize postShort lin3e636_base.clockState lin3e637_depth.horizon.
Local Open Scope nat_scope.
Local Transparent profile.
Local Opaque lin3e637_depth.deepState lin3e637_depth.deepDate lin3e637_depth.finalPrice lin3e637_depth.fundedRows.
From L3 Require Import lin3e638_route lin3e606_gate.
Local Open Scope nat_scope.
Local Opaque profile lin3e472_room.finalQ nextKind nextSize depthResult canReach.
Definition clockPath n bare j rho c :=
 let k:=level n in let s:=nextKind (Swept bare) rho in
 let p:=nextSize (Swept bare) j (altitude k 1) rho in
 exists D digit,length D=3 /\ due D 3 /\
 postShort n D (profile k 1) (amount k 1) s p digit (k-1) c /\
 forall b m,canReach k D b m -> depthResult n D b m s p c.
Theorem level_clock n bare j gd rho src :
 LevelInv n bare j gd rho src -> inRange (level n) bare j gd ->
 exists c,src -[tm]->+ c /\ clockPath n bare j rho c.
Proof.
 intros Start G. assert (K:7<=level n) by (pose proof (proj1 Start);unfold level;lia).
 destruct (second_entry _ _ _ _ _ _ Start G) as (mid & Move & Request).
 destruct (real_start _ _ _ _ _ _ K G Request) as (D & digit & dst & Len & Due & Path & H).
 exists dst. split;[exact (progress_trans _ _ _ _ Move Path)|].
 exists D,digit. refine (conj Len (conj Due (conj H _))).
 intros b m B. exact (post_depth _ _ _ _ _ _ b m K Len H B).
Qed.
