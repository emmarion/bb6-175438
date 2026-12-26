From L3 Require lin3e41_tow lin3e42_fast lin3e570_row lin3e572_step lin3e573_order lin3e587_edge lin3e627_cost lin3e634_seed lin3e635_stream lin3e636_ports lin3e647_price lin3i14_e647_cut lin3i14_e647_shift.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e635_stream lin3e572_step lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund parent_age.
Local Open Scope nat_scope.
Local Transparent parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3i14_e636_ports.visits.
From L3 Require Import lin3e627_cost lin3e573_order lin3e587_edge.
Local Open Scope nat_scope.
Local Transparent lin3i14_e636_ports.visits shifted beside.
Local Opaque present rowFund lin3e583_pass.routeActions lin3e632_row.exactRow.
From L3 Require Import lin3i14_e647_cut lin3i14_e647_shift.
Local Open Scope nat_scope.
Local Transparent parent_age.
From L3 Require Import lin3e647_price.
Lemma cut_or_keep n D Q d r m A h lo u :
 0<lo -> lo<=m -> lin3e587_edge.inRange d r (lo-1) ->
 rowRules d r h -> capped n D Q d r m A -> priceStop d r m u ->
 lo<=u /\ capped n D Q d r u A.
Proof.
 intros H L [B C] (G & Pos & _ & _ & Y) V (U & E & F).
 assert (J:lo<=u).
 { destruct E as [E|E];[lia|]. apply Nat.nlt_ge. intro W.
   pose proof (row_order _ _ u (lo-1) G Pos ltac:(lia)). lia. }
 split;[exact J|]. destruct E as [->|E];[exact V|].
 destruct (Nat.eq_dec u m) as [->|W];[exact V|].
 assert (X:failsPrice d r u).
 { split;[exact G|]. split;[exact Pos|]. split;[lia|]. split;[split;[exact B|apply F;lia]|exact E]. }
 exact (first_cut n D Q d r m A u (proj1 V) ltac:(lia) X (Y _ X)).
Qed.
Theorem next_cap n D Q d r f h m A lo :
 let p:=parent_age h lo in
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 ->
 rowRules d r h -> lin3e587_edge.inRange d r (p-1) ->
 capped n D Q d r m A -> p<=m ->
 exists j,lo<=j /\ parent_age h j<=m /\ childLimit d r h m j /\
    capped n (S D) (shiftedDate Q h) f (next_input d r h) j (shifted A d r h).
Proof.
 intros p R N H M Rules B Cap J.
 destruct (price_stop d r m) as (u & X & _).
 destruct (cut_or_keep n D Q d r m A h p u ltac:(unfold p,parent_age;lia) J B Rules Cap X)
    as (L & V).
 pose proof (proj1 X).
 set (j:=(u-h-4)/4).
 assert (G:lo<=j /\ parent_age h j<=u<=parent_age h j+3).
 { pose proof (Nat.div_mod (u-h-4) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (u-h-4) 4 ltac:(lia)).
   unfold p,parent_age,j in *. lia. }
 destruct Rules as (_ & _ & F & Pay & _).
 assert (W:forall i,i<u -> rowFund d r i) by (intros i I;exact (F i (proj2 (proj2 X) _ I))).
 exists j. split;[lia|]. split;[lia|]. split;[exists u;exact (conj X (proj2 G))|].
 apply (cap_child _ _ _ _ _ _ _ _ _ _ R N H M V (proj2 G)).
 - intros t T. apply Pay. intros i I. apply W. unfold parent_age in *. lia.
 - intros i I. apply W. lia.
Qed.
