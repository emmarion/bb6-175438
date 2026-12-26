From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_stream lin3e570_row lin3e570_ready lin3e570_block lin3e570_chain lin3e571_last lin3e566_core lin3e582_flow lin3e583_pass lin3e583_lift lin3e583_block.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma route_one d r h z t a p b e v :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) (thirdDate h) 4 a p z b e w /\
    overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exact (route_four d r (localDate (S h)) (rowGap d r h) z a p t b e v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V).
Qed.
Theorem route_chain d r h q z t a p b e v :
 RegA (dP d) -> (forall i,i<=h+q -> routePaid d r i) ->
 overRow d r h z t ->
 routeActions (Pnx (dP d)) (childClock d r) h q a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) (thirdDate h) (4*q) a p z b e w /\
    overRow d r (h+q) w v.
Proof.
 intro R. revert h z t a p. induction q as [|q IH];intros h z t a p F T V.
 - destruct V as (-> & -> & ->). rewrite Nat.add_0_r. exists z. split;[repeat split;reflexivity|exact T].
 - destruct V as (c & j & u & W & A).
   destruct (route_one d r h z t a p c j u R (fun i H=>F i ltac:(lia)) T W) as (s & Y & L).
   destruct (IH (S h) s u c j (fun i H=>F i ltac:(lia)) L A) as (w & J & B).
   exists w. replace (h+S q) with (S h+q) by lia. split;[|exact B].
   replace (4*S q) with (4+4*q) by lia. apply (route_join _ _ _ 4 (4*q) _ _ _ c j s _ _ _ Y).
   replace (thirdDate h+4) with (thirdDate (S h)) by (unfold thirdDate;lia). exact J.
Qed.
Lemma upper_receipt d r h z p t e v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) true p t false e v ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 true p z true p s /\
   routeAt (dP d) (rowIn d r (thirdDate h+3)) true p s false e w /\ List.tl w=v.
Proof.
 intros R F T V. unfold overRow in T.
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (route_four_detail d r (localDate (S h)) (rowGap d r h) z true p t false e v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & _).
 exists s,w. auto.
Qed.
Definition routeCovered P f i N h a p z :=
 forall q j t e w, h+q<N -> e+3<=i ->
   routeActions P f h q a p z true j t ->
   routeAt P (f (h+q)) true j t false e w ->
   w<>[] -> lastPrice e w.
Lemma route_next P f i N h a p z q b e w :
 routeCovered P f i N h a p z -> routeActions P f h q a p z b e w ->
 routeCovered P f i N (h+q) b e w.
Proof.
 intros C V m j t g s H B T W U.
 apply (C (q+m) j t g s);[lia|exact B| |rewrite Nat.add_assoc;exact W|exact U].
 exact (route_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ V T).
Qed.
Theorem route_child d r i N M h a p z t :
 RegA (dP d) -> thirdDate M<=N -> (forall l,l<=M -> routePaid d r l) ->
 overRow d r h z t -> routeCovered (dP d) (rowIn d r) i N (thirdDate h) a p z ->
 routeCovered (Pnx (dP d)) (childClock d r) i M h a p t.
Proof.
 intros R H F T C q j u e w L Cap U V W.
 destruct (route_chain d r h q z t a p true j u R (fun l B=>F l ltac:(lia)) T U) as (s & B & D).
 destruct (upper_receipt d r (h+q) s j u e w R (fun l J=>F l ltac:(lia)) D V) as (v & y & A & Y & E).
 pose proof (route_next _ _ _ _ _ _ _ _ _ _ _ _ C B) as Z0.
 replace (thirdDate h+4*q) with (thirdDate (h+q)) in Z0 by (unfold thirdDate;lia).
 rewrite <-E in W |- *. apply price_tail;[|exact W].
 exact (Z0 3 j v e y ltac:(unfold thirdDate in *;lia) Cap A Y
    ltac:(intro Q;rewrite Q in W;contradiction)).
Qed.
