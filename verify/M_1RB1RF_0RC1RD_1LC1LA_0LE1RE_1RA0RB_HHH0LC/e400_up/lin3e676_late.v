From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e41_tow lin3e437_six lin3e525_depth lin3e548_count lin3e548_cut lin3e549_bounds lin3e551_gap lin3e554_source lin3e570_row lin3e583_call lin3e617_lift lin3e634_expose lin3e636_base lin3e650_root lin3e650_second lin3e668_last lin3e668_wrap lin3e673_free lin3e674_clock lin3e674_root lin3e91_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e617_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e634_expose lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e91_chain.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e636_base.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits clockState.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e437_six lin3e554_source lin3e636_base.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice lin3e573_order.capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_root lin3e650_second.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn secondD.
Local Open Scope nat_scope.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque hasLimit rowFund lin3e647_cut.capped clockState lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Transparent lin3e647_cut.capped hasLimit lin3e636_ports.visits present.
Local Opaque lin3e627_cost.firstLoss lin3e632_row.exactRow.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile.
Local Opaque lin3e634_seed.next_input rowPrice rowFund lin3e550_first.firstPrice rowIn present.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile.
Local Open Scope nat_scope.
Local Opaque present lin3e666_tail.flexible.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile rowFund.
From L3 Require Import lin3e668_last lin3e548_cut lin3e583_call.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e666_tail.flexible secondD clockState.
From L3 Require Import lin3e668_wrap.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape rowIn.
Local Opaque lin3e540_touch.atDate lin3e502_date.first_date lin3e573_order.valueAt lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent lin3e257_measured.lowD lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due lin3e223_place.upperP lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent present.
Local Open Scope nat_scope.
Local Opaque lin3e108_end.UKg lin3e227_upper.tollL lin3e9_unit.KR lin3e9_unit.AP lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Transparent lin3e594_prefix.passGaps lin3e573_order.valueAt lin3e227_upper.tollL.
From L3 Require Import lin3e673_free.
Local Open Scope nat_scope.
Local Opaque lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e672_lean.walks.
From L3 Require Import lin3e674_clock lin3e674_root lin3e551_gap lin3e634_expose.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Transparent lin3e578_head.rootCall secondD clockState extended.
Theorem extended_walk n m C :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 7<=k -> lin3e548_cut.firstOver k C -> callDate m<C<=callDate (S m) ->
 walkingVisits (dP d) (rowIn d r) (S m) (extended n m C).
Proof.
 intros k d r K F L R j t c w Tail M H Path.
 unfold extended in H |- *. destruct (Nat.leb_spec0 j m);[|lia].
 destruct H as (z & T & B & Free). pose proof (no_caller _ _ _ _ _ _ _ B) as Eq.
 unfold d,r in Path. rewrite second_input,<-Eq in Path.
 assert (U:callDate j<C) by (unfold callDate in *;lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 destruct (walk_root k j z R Tail w K T (proj1 F _ U) Path) as (v & A & E & Sh & Stock & Rest).
 destruct (free_walk n _ R (callDate j) z c Tail v (earlier_room n (callDate j) (S (C-1)) ltac:(lia) Room) Free A)
   as (mid & Move & Next).
 set (b:=if S j<=?m then callDate (S j) else C).
 assert (W:callDate j<b<=C /\ b<=callDate (S j)).
 { unfold b. destruct (Nat.leb_spec0 (S j) m);unfold callDate in *;lia. }
 set (q:=b-S (callDate j)).
 assert (D:S (callDate j)+q=b) by (unfold q;lia).
 assert (J:S (callDate j) mod 4=0).
 { symmetry. apply (Nat.mod_unique _ _ (3+j));unfold callDate;lia. }
 replace (launch (S j)) with (S (callDate j)) in Sh by (unfold callDate,launch;lia).
 destruct (idle_end k (S (callDate j)) q v ltac:(lia) Sh
    (fun i I=>proj1 F i ltac:(lia)) ltac:(unfold callDate in *;lia) Stock) as (y & Y & P & G & V & Left).
 destruct (flat_prefix n (Fb1R (S n)) Tail _ q 0 v y mid
   (earlier_room n (S (callDate j)+q) (S (C-1)) ltac:(lia) Room)
   (route_prior _ _ _ _ _ _ _ _ _ _ (V false 0)) Next) as (dst & Run & Out).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Move Run)|].
 rewrite D in P,G,Out. rewrite E in Y. unfold b in P,G,Out,D.
 destruct (Nat.leb_spec0 (S j) m).
 - unfold callerState,clockState,lin3e617_lift.pending. fold k. rewrite second_input.
   exists y. split.
   + split;[exact P|]. exists v. split;[exact Rest|].
     replace q with 3 in G by (unfold callDate in D;lia).
     replace (S (callDate j)) with (launch (S j)) in G by (unfold launch,callDate;lia). exact G.
   + split;[rewrite Y;constructor|exact Out].
 - exists y,Tail. rewrite Y. exact (conj P (conj Left (conj Out eq_refl))).
Qed.
