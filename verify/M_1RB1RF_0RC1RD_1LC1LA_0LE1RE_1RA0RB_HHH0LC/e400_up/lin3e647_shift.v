From BusyCoq Require Individual62 TM.
From L3 Require lin3e257_forget lin3e41_tow lin3e42_fast lin3e551_read lin3e570_row lin3e572_step lin3e634_seed lin3e635_stream lin3e636_law lin3e636_ports lin3e640_quiet lin3e647_cut lin3r_rules.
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
From L3 Require Import lin3e636_ports lin3e636_law.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund parent_age.
Local Open Scope nat_scope.
Local Transparent parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e551_read.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
From L3 Require Import lin3e257_forget lin3e636_ports.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn visits.
From L3 Require Import lin3e640_quiet.
Local Open Scope nat_scope.
Local Transparent visits shifted beside.
Local Opaque present rowFund lin3e583_pass.routeActions lin3e632_row.exactRow.
From L3 Require Import lin3e647_cut.
Local Open Scope nat_scope.
Local Transparent parent_age.
Local Opaque cutAt.
Lemma residual n d r A m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> stops n d r m A ->
 j<=m<=j+3 -> (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst,c -[tm]->+ dst /\ cutAt n R dst.
Proof.
 intros Flat Stop J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exact (Stop _ _ _ H P).
 - destruct (quiet_steps d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & _).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (s & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   destruct (Stop _ _ _ Next End) as (dst & Path & Out).
   exists dst. exact (conj (progress_trans _ _ _ _ Move Path) Out).
Qed.
Theorem cap_child n D Q d r f h m A j :
 let p:=parent_age h j in
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 ->
 capped n D Q d r m A -> p<=m<=p+3 ->
 through_age d r h j -> (forall i,p<=i<m -> rowFund d r i) ->
 capped n (S D) (shiftedDate Q h) f (next_input d r h) j (shifted A d r h).
Proof.
 intros p R N H M [V Stop] L F W. split.
 - exact (visits_deeper n (S D) Q A d r h f j R N H M F
      (visit_le _ _ _ _ _ _ _ _ (proj1 L) V)).
 - intros Rt t c (z & (P & E & _) & C) _.
   exact (residual n d r A m p Rt z c (proj1 V) Stop L W P ltac:(rewrite E;reflexivity) C).
Qed.
