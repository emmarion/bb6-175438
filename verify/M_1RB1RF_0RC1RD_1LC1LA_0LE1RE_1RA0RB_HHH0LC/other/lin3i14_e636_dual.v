From BusyCoq Require Individual62.
From L3 Require lin3e41_tow lin3e42_fast lin3e521_scale lin3e570_row lin3e572_step lin3e615_edit lin3e629_loop lin3e633_edit lin3e634_seed lin3e635_feed lin3e635_stream lin3e636_ports lin3i14_e636_ports.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e615_edit lin3e41_tow lin3e42_fast lin3e521_scale.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e633_edit lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e629_loop lin3e635_stream lin3e635_feed lin3e572_step lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports lin3i14_e636_ports.
Local Open Scope nat_scope.
Lemma short_child d r h f m A :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h m ->
 flatVisits (dP d) (rowIn d r) (parent_age h m) A ->
 shortVisits (dP d) (rowIn d r) (parent_age h m) A ->
 shortVisits (dP f) (rowIn f (next_input d r h)) m (shifted A d r h).
Proof.
 intros R N H M F Flat Short Rt j t c v C i s p q B Reg Size Tail (z & T & Start) Run.
 pose proof (response_exists _ _ _ _ _ _ Run) as Non.
 destruct (beside_short d r h f j z t _ _ v R N H M (fun l I=>F l ltac:(lia)) T Run)
   as (w & a & Path & Step & End).
 destruct (Flat Rt (parent_age h j) z c 3 true (dbHeight C i) a ltac:(unfold parent_age;lia) ltac:(lia) Start Path)
   as (mid & Move & Next).
 destruct (Short Rt (parent_age h j+3) a mid w C i s p ltac:(unfold parent_age;lia) Reg Size Tail Next Step)
   as (rho & R1 & y & dst & Digit & Eq & Band & Back & Done).
 exists rho,R1,y,dst. split;[exact Digit|].
 refine (conj Eq (conj Band (conj (progress_trans _ _ _ _ Move Back) _))).
 exists (paidRows y w). split;[exact (beside_paid _ _ _ _ _ _ y End Non)|].
 rewrite age_step. exact Done.
Qed.
Lemma marker_child d r h f m A :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h m ->
 flatVisits (dP d) (rowIn d r) (parent_age h m) A ->
 markerVisits (dP d) (rowIn d r) (parent_age h m) A ->
 markerVisits (dP f) (rowIn f (next_input d r h)) m (shifted A d r h).
Proof.
 intros R N H M F Flat Short Rt j t c v C x u s p q B Size Tail (z & T & Start) Run.
 assert (Non:v<>[]) by (destruct Run as (ds & ss & _ & _ & ->);apply refill_nonempty).
 destruct (beside_marker d r h f j z t C x u v R N H M (fun l I=>F l ltac:(lia)) T Run)
   as (w & a & Path & Step & End).
 destruct (Flat Rt (parent_age h j) z c 3 false 0 a ltac:(unfold parent_age;lia) ltac:(lia) Start Path)
   as (mid & Move & Next).
 destruct (Short Rt (parent_age h j+3) a mid w C x u s p ltac:(unfold parent_age;lia) Size Tail Next Step)
   as (R1 & y & dst & Eq & Band & Back & Done).
 exists R1,y,dst.
 refine (conj Eq (conj Band (conj (progress_trans _ _ _ _ Move Back) _))).
 exists (paidRows y w). split;[exact (beside_paid _ _ _ _ _ _ y End Non)|].
 rewrite age_step. exact Done.
Qed.
