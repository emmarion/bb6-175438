From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e551_read lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge.
Import ListNotations.
From L3 Require Import lin3e558_quiet lin3e594_pass lin3e664_solid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL KR valueAt passGaps rowIn AP.
From L3 Require Import lin3e766_place lin3e766_lean.
Local Open Scope nat_scope.
Local Opaque rowPrice.
Definition spareRear d x G T :=
 let P:=dP d in
 if (x<=?AP P)%Z then crossedRear P x G T
 else trailRuns [sixGap P] (slotChild P x G (fall d x) T).
Lemma spare_room d r u z j G b :
 viable d r -> present d r u z -> visible z=(j,G,None,b) ->
 (4096<=G)%N /\ (KR (dP d)+tollL (dP d)+4<=Z.of_N G)%Z.
Proof.
 intros V [_ Stock] View. unfold stocked in Stock. rewrite View in Stock.
 cbn [pocket lin3e34_tr.GI] in Stock.
 assert (K:1<=dP d) by (pose proof (proj1 (proj1 (proj2 V)));lia).
 pose proof (KR_UKg _ K). pose proof (AP_UKg _ K).
 pose proof (proj1 (two_landings _ (proj1 (proj2 V)))).
 assert (U:UKg (dP d)=tollL (dP d)) by exact (UKg_C _).
 pose proof (UKg_C (dP d)) as Un. destruct b;unfold B0of in *;lia.
Qed.
Local Transparent valueAt.
Theorem spare_turn d r u G T :
 let P:=dP d in let h:=u/2 in let x:=valueAt d r u h in
 viable d r -> rapid d -> durable d r u -> linedUp d -> markedFrom d r u ->
 intact d r u h -> (4096<=G)%N -> (KR P+tollL P+4<=Z.of_N G)%Z ->
 (dM d<x<tollL P)%Z ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[G],None,None)] T w Y /\
 kept d r (S u) h Y w (spareRear d x G T).
Proof.
 intros P h x V A Long Line Dig Old Min Room E.
 assert (U:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 destruct (lin3e664_prefix.usable d r u V) as (M & Next & Bounds).
 assert (Eq:wideMarker d r u=h).
 { destruct (lt_dec (wideMarker d r u) h) as [J|J];[|unfold h in *;lia].
   pose proof (proj1 (first_iff d r u V A) (or_introl J)) as W.
   change (tollL P<=x)%Z in W. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:paidSteps d r u h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - exact (Long u i (le_n _) (Nat.lt_le_incl _ _ J) (Bounds i J)). }
 unfold spareRear. fold P. destruct (x<=?AP P)%Z eqn:Test.
 - apply Z.leb_le in Test.
   assert (Steps:paidSteps d r u (S h)).
   { intros i J. destruct (Nat.eq_dec i h) as [->|N];[|exact (Paid i ltac:(lia))].
     pose proof (proj1 V) as D. destruct A as (_ & _ & Cost & _).
     assert (B:(dlo d<=x)%Z).
     { pose proof (mark_order d r 0 0 u h D (proj1 (proj2 (proj2 V))) (le_n _) U ltac:(lia) ltac:(lia)) as F.
       change (valueAt d r 0 0<=x)%Z in F.
       assert (Q:valueAt d r 0 0=r).
       { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
       rewrite Q in F. pose proof (proj2 (proj2 (proj2 V))). lia. }
     split;[fold x;lia|exact (Long u h (le_n _) (le_n _) (conj B Test))]. }
   destruct (slot_walk d r u h G T V Old U Steps Min Room) as (w & W & R).
   exists w,T. exact (conj W (conj Next R)).
 - apply Z.leb_gt in Test.
   pose proof (proj2 (aligned_drop d x Line (Dig u h (le_n _) (le_n _)) (conj Test (proj2 E)))) as Drop.
   exists (afterLean d r u h),(slotChild P x G (fall d x) T). split.
   + exact (slot_lean d r u h (fall d x) T G V Min ltac:(fold P;lia) U Old Paid (conj Test (proj2 E)) Drop).
   + split;[exact Next|]. unfold afterLean. cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity.
Qed.
