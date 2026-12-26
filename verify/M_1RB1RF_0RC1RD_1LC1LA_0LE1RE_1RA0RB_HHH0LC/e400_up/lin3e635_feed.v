From L3 Require lin3e41_tow lin3e42_fast lin3e570_row lin3e572_step lin3e582_flow lin3e583_pass lin3e615_edit lin3e630_odd lin3e634_gate lin3e634_pass lin3e634_seed lin3e635_ready lin3e635_stream.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e570_row lin3e630_odd lin3e634_seed lin3e42_fast lin3e572_step.
Import ListNotations.
From L3 Require Import lin3e635_ready.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e549_fee.toRow lin3e549_weight.nextCore lin3e549_error.sendNext lin3e549_fee.fromRow lin3e288_reserve.rich lin3e549_field.cycleCore.
From L3 Require Import lin3e635_stream lin3e634_gate lin3e583_pass lin3e582_flow lin3e634_pass lin3e615_edit.
Local Open Scope nat_scope.
Local Opaque rowIn lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_lift.emptySlots marked.
Theorem beside_short d r h f i z t p e v :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h (S i) ->
 beside d r h i z t ->
 routeAt (dP f) (rowIn f (next_input d r h) i) true p t false e v ->
 exists w s,routeActions (dP d) (rowIn d r) (parent_age h i) 3 true p z true p s /\
   routeAt (dP d) (rowIn d r (parent_age h i+3)) true p s false e w /\
   beside d r h (S i) w v.
Proof.
 intros R N H M F T V.
 rewrite <-(child_stream d r h f i R N H M F), (proj1 N) in V.
 pose proof (F (S i) ltac:(lia)) as A. replace (h+4*S i) with (h+4*i+4) in A by lia.
 destruct (odd_four_detail d r (parent_age h i) _ z true p t false e v R (odd_plus _ (phase_odd h i M))
  (next_four d r (h+4*i) R (F i ltac:(lia)) A) T V) as (w & s & Run & Visit & _ & End).
 exists w,s. refine (conj Run (conj Visit _)). unfold beside,parent_age.
 replace (h+4*S i) with (h+4*i+4) by lia. exact End.
Qed.
Theorem beside_marker d r h f i z t C x u v :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h (S i) ->
 beside d r h i z t ->
 marked (dP f) (rowIn f (next_input d r h) i) t C x u v ->
 exists w s,routeActions (dP d) (rowIn d r) (parent_age h i) 3 false 0 z false 0 s /\
   marked (dP d) (rowIn d r (parent_age h i+3)) s C x u w /\
   beside d r h (S i) w v.
Proof.
 intros R N H M F T V.
 rewrite <-(child_stream d r h f i R N H M F), (proj1 N) in V.
 pose proof (F (S i) ltac:(lia)) as A. replace (h+4*S i) with (h+4*i+4) in A by lia.
 destruct (marked_four d r (parent_age h i) _ z C x u t v R (odd_plus _ (phase_odd h i M))
  (next_four d r (h+4*i) R (F i ltac:(lia)) A) T V) as (w & s & Run & Visit & _ & End).
 exists w,s. refine (conj Run (conj Visit _)). unfold beside,parent_age.
 replace (h+4*S i) with (h+4*i+4) by lia. exact End.
Qed.
Lemma beside_paid d r h i z t y :
 beside d r h i z t -> t<>[] -> beside d r h i (paidRows y z) (paidRows y t).
Proof. exact (replace_last _ _ _ _ _ _ y). Qed.
Lemma age_step h i : parent_age h (S i)=S (parent_age h i+3).
Proof. unfold parent_age;lia. Qed.
