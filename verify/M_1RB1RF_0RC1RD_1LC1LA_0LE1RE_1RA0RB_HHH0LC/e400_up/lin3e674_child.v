From BusyCoq Require Individual62.
From L3 Require lin3e41_tow lin3e42_fast lin3e570_row lin3e572_step lin3e583_pass lin3e634_gate lin3e634_seed lin3e635_feed lin3e635_ready lin3e635_stream lin3e636_ports lin3e672_lean lin3e674_clock lin3e674_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e635_feed lin3e41_tow lin3e42_fast lin3e570_row lin3e572_step lin3e583_pass lin3e634_gate lin3e634_seed lin3e635_ready lin3e635_stream lin3e636_ports lin3e674_pass lin3e674_clock lin3e672_lean.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowIn lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_lift.emptySlots walks.
Theorem beside_walk d r h f i z t Rt v Tail :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h (S i) ->
 beside d r h i z t ->
 walks (dP f) (rowIn f (next_input d r h) i) t Rt v Tail ->
 exists w s,routeActions (dP d) (rowIn d r) (parent_age h i) 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (parent_age h i+3)) s Rt w Tail /\
   beside d r h (S i) w v.
Proof.
 intros R N H M F T V.
 rewrite <-(child_stream d r h f i R N H M F), (proj1 N) in V.
 pose proof (F (S i) ltac:(lia)) as A. replace (h+4*S i) with (h+4*i+4) in A by lia.
 destruct (walk_four d r (parent_age h i) _ z Rt Tail t v R (odd_plus _ (phase_odd h i M))
  (next_four d r (h+4*i) R (F i ltac:(lia)) A) T V) as (w & s & Run & Visit & _ & End).
 exists w,s. refine (conj Run (conj Visit _)). unfold beside,parent_age.
 replace (h+4*S i) with (h+4*i+4) by lia. exact End.
Qed.
Lemma walking_child d r h f m A :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h m ->
 flatVisits (dP d) (rowIn d r) (parent_age h m) A ->
 walkingVisits (dP d) (rowIn d r) (parent_age h m) A ->
 walkingVisits (dP f) (rowIn f (next_input d r h)) m (shifted A d r h).
Proof.
 intros R N H M F Flat Short Rt j t c v Tail B (z & T & Start) Run.
 destruct (beside_walk d r h f j z t Rt v Tail R N H M (fun l I=>F l ltac:(lia)) T Run)
   as (w & a & Path & Step & End).
 destruct (Flat Rt (parent_age h j) z c 3 false 0 a ltac:(unfold parent_age;lia) ltac:(lia) Start Path)
   as (mid & Move & Next).
 destruct (Short Rt (parent_age h j+3) a mid w Tail ltac:(unfold parent_age;lia) Next Step)
   as (dst & Back & Done).
 exists dst. split;[exact (progress_trans _ _ _ _ Move Back)|].
 exists w. split;[exact End|]. rewrite age_step. exact Done.
Qed.
