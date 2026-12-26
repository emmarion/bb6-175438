From L3 Require lin3e41_tow lin3e42_fast lin3e549_error lin3e570_lift lin3e570_row lin3e570_slots lin3e572_step lin3e582_flow lin3e583_pass lin3e630_odd lin3e630_seed lin3e634_gate lin3e634_seed lin3e635_ready lin3e635_step.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e570_row lin3e630_odd lin3e630_seed lin3e549_error lin3e570_slots lin3e634_seed lin3e42_fast lin3e572_step.
Import ListNotations.
From L3 Require Import lin3e635_ready.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e549_fee.toRow lin3e549_weight.nextCore sendNext lin3e549_fee.fromRow lin3e288_reserve.rich lin3e549_field.cycleCore.
From L3 Require Import lin3e635_step lin3e634_gate lin3e570_lift lin3e583_pass lin3e582_flow.
Local Open Scope nat_scope.
Local Transparent sendNext.
Definition through_age d r h i :=
 forall m,m<=i -> fourFund d r (h+4*m).
Definition parent_age h i:=h+4*i+4.
Definition beside d r h i z t :=
 emptySlots d r (parent_age h i) (keptAt d r (h+4*i)) z t.
Lemma phase_odd h i : h mod 2=1 -> (h+4*i) mod 2=1.
Proof. intro H. rewrite Nat.Div0.add_mod,Nat.Div0.mul_mod,H. reflexivity. Qed.
Local Opaque next_input lin3e39_link.scG.
Theorem child_stream d r h f i :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h (S i) ->
 next_input d r (h+4*i)=rowIn f (next_input d r h) i.
Proof.
 intros R N H M. induction i as [|i IH];intro F.
 - replace (h+4*0) with h by lia. reflexivity.
 - replace (h+4*S i) with (h+4*i+4) by lia.
   rewrite (odd_step d r (h+4*i) R ltac:(lia) (phase_odd h i M) (F i ltac:(lia))).
   + rewrite IH by (intros m B;apply F;lia).
     destruct N as (_ & L & K). unfold rowIn,sendNext. rewrite L,K. reflexivity.
   + replace (h+4*i+4) with (h+4*S i) by lia. apply F. lia.
   + replace (h+4*i+4+4) with (h+4*S (S i)) by lia. apply F. lia.
Qed.
Local Transparent next_input.
Local Opaque rowIn sentAt keptAt.
Theorem beside_one d r h f i z t a p b e v :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h (S i) ->
 beside d r h i z t ->
 routeAt (dP f) (rowIn f (next_input d r h) i) a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) (parent_age h i) 4 a p z b e w /\
   beside d r h (S i) w v.
Proof.
 intros R N H M F T V.
 rewrite <-(child_stream d r h f i R N H M F), (proj1 N) in V.
 pose proof (F (S i) ltac:(lia)) as A. replace (h+4*S i) with (h+4*i+4) in A by lia.
 destruct (odd_four d r (parent_age h i) _ z a p t b e v R (odd_plus _ (phase_odd h i M))
  (next_four d r (h+4*i) R (F i ltac:(lia)) A) T V) as (w & Run & End).
 exists w. split;[exact Run|]. unfold beside,parent_age.
 replace (h+4*S i) with (h+4*i+4) by lia. exact End.
Qed.
