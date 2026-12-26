From L3 Require lin3e41_tow lin3e42_fast lin3e570_row lin3e572_step lin3e583_pass lin3e634_seed lin3e635_stream lin3e636_ports.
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
From L3 Require Import lin3e570_row lin3e583_pass.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e635_stream lin3e572_step lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Theorem beside_chain d r f h i q z t a p b e v :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h (i+q) ->
 beside d r h i z t ->
 routeActions (dP f) (rowIn f (next_input d r h)) i q a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) (parent_age h i) (4*q) a p z b e w /\
    beside d r h (i+q) w v.
Proof.
 intros R N G M. revert i z t a p. induction q as [|q IH];intros i z t a p F T V.
 - destruct V as (-> & -> & ->). rewrite Nat.add_0_r. exists z. split;[repeat split;reflexivity|exact T].
 - destruct V as (c & j & u & W & A).
   destruct (beside_one d r h f i z t a p c j u R N G M (fun l H=>F l ltac:(lia)) T W) as (s & Y & L).
   destruct (IH (S i) s u c j (fun l H=>F l ltac:(lia)) L A) as (w & J & B).
   exists w. replace (i+S q) with (S i+q) by lia. split;[|exact B].
   replace (4*S q) with (4+4*q) by lia. apply (route_join _ _ _ 4 (4*q) _ _ _ c j s _ _ _ Y).
   replace (parent_age h i+4) with (parent_age h (S i)) by (unfold parent_age;lia). exact J.
Qed.
Lemma flat_child d r h f m A :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h m ->
 flatVisits (dP d) (rowIn d r) (parent_age h m) A ->
 flatVisits (dP f) (rowIn f (next_input d r h)) m (shifted A d r h).
Proof.
 intros R N H M F Flat Rt j t c q a p v B Pos (z & T & Start) Run.
 destruct (beside_chain d r f h j q z t a p a p v R N H M (fun i I=>F i ltac:(lia)) T Run)
   as (w & Path & End).
 destruct (Flat Rt (parent_age h j) z c (4*q) a p w ltac:(unfold parent_age;lia) ltac:(lia) Start Path)
   as (dst & Move & Next).
 exists dst. split;[exact Move|]. exists w. split;[exact End|].
 replace (parent_age h (j+q)) with (parent_age h j+4*q) by (unfold parent_age;lia). exact Next.
Qed.
