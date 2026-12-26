From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e108_end lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e103_asc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e9_unit lin3e15_cross lin3e8_arith lin3e11_inv lin3e40_cross lin3e672_budget lin3e32_lv2.
Import ListNotations.
From L3 Require Import lin3e594_pass lin3e664_solid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL KR valueAt passGaps rowIn AP.
Definition crossed P x G :=
 let g:=Z.to_N (Z.of_N G-4+4*x-KR P-tollL P) in
 ([Z.to_N (KR P+4-3*x);sixGap P],Some g,@None N).
Definition crossedRear P x G T := runsZ P [crossed P x G] T.
Lemma full_record d r u h :
 LvD d -> intact d r u h -> h<=u ->
 trR (KR (dP d)) (rowIn d r u) (map gz (passGaps d r u h)) =
   map (valueAt d r u) (seq 0 h) ++ [valueAt d r u h].
Proof.
 intros D I L. rewrite lin3e32_lv2.trR_split.
 destruct (solid_record d r u h D I L) as [A B]. rewrite A,B. reflexivity.
Qed.
Lemma slot_pass d r u h G :
 LvD d -> intact d r u h -> h<=u -> paidSteps d r u (S h) -> (4096<=G)%N ->
 CrossG [dcl d] (dP d) (rowIn d r u) (passGaps d r u h++[G]).
Proof.
 intros D I L Steps Y. apply partial_scan.
 - apply Forall_app. split;[exact (proj2 (solid_gaps _ _ _ _ D I))|]. constructor;[exact Y|constructor].
 - rewrite map_app. cbn [map]. rewrite lin3e11_inv.trR_snoc,(full_record _ _ _ _ D I L).
   apply Forall_app. split.
   + rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply Steps. lia.
   + constructor;[exact (Steps h (le_n _))|constructor].
Qed.
Local Transparent tollL passGaps valueAt.
Lemma slot_walk d r u h G T :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> intact d r u h -> h<=u -> paidSteps d r u (S h) ->
 (4096<=G)%N -> (KR P+tollL P+4<=Z.of_N G)%Z ->
 exists w,walks P (rowIn d r u) [(passGaps d r u h++[G],None,None)] T w T /\
 runsZ P w T=trailRuns (passGaps d r (S u) h) (crossedRear P x G T).
Proof.
 intros P x V I L Steps Y Bound.
 destruct V as (D & Sz & _). pose proof (slot_pass _ _ _ _ _ D I L Steps Y) as C.
 pose proof (full_record _ _ _ _ D I L) as Rec. fold P x in Rec.
 pose proof (proj1 (solid_record _ _ _ _ D I L)) as Last. fold P x in Last.
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (H:1<=P) by (pose proof (proj1 Sz);unfold P;lia).
 pose proof (proj1 (Steps h (le_n _))) as Pos. fold x in Pos.
 assert (Cost:(0<=tollL P)%Z).
 { assert (E:UKg P=tollL P) by exact (UKg_C P). rewrite <- E. pose proof (AP_UKg P H). pose proof (proj1 (two_landings P Sz)). lia. }
 destruct (crossed P x G) as [[gs a] b] eqn:E.
 exists [(passGaps d r (S u) h++gs,a,b)]. split.
 - unfold crossed in E. injection E as <- <- <-.
   intros X B. apply ascV_W.
   pose proof (ascV_placeG _ _ X _ _ None [] Ok Step ltac:(lia) H C) as A.
   cbv zeta in A. fold P in A. rewrite !map_app in A. cbn [map] in A. rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.rAt_snoc,Rec,Last,
      <- (KR_KU P H),map_app in A. cbn [map] in A.
   fold (tollL P) in A. rewrite <-app_assoc in A.
   unfold passGaps,gapsOf,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
   unfold gz in A. exact (A ltac:(lia) ltac:(lia)).
 - unfold crossedRear. rewrite E. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
