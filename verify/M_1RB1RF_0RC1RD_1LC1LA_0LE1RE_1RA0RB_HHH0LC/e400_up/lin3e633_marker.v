From L3 Require lin3e20_zone lin3e223_place lin3e257_budget lin3e258_forecast lin3e261_pay lin3e280_gap lin3e281_clear lin3e299_loose lin3e306_gap lin3e34_tr lin3e41_tow lin3e42_fast lin3e537_cross lin3e537_drive lin3e539_unwind lin3e540_touch lin3e546_gate lin3e549_bounds lin3e578_head lin3e582_child lin3e582_rows lin3e614_lift lin3e625_root.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e540_touch lin3e546_gate lin3e549_bounds lin3e578_head.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e614_lift lin3e539_unwind lin3e299_loose lin3e537_drive.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
From L3 Require Import lin3e257_budget lin3e258_forecast lin3e261_pay lin3e280_gap lin3e281_clear lin3e306_gap lin3e537_cross lin3e582_child lin3e582_rows lin3e625_root.
Local Open Scope nat_scope.
Inductive markerPlan : nat -> list ldat -> list lst -> Z -> nat -> Z -> Z -> Prop :=
| at_marker w x v : RegA (dP w) -> loneAdmission w x -> short_gap (dP w) v ->
    markerPlan (dP w) [] [] x (dP w) x v
| to_marker w ds ss r rs G g gf C x v :
   let row:lst:=(rs,G,Some g,Some gf) in
   readyRow w r rs G g gf ->
   markerPlan (Pnx (dP w)) ds ss (forecast w r (brief row)) C x v ->
   markerPlan (dP w) (w::ds) (row::ss) r C x v.
Lemma markerPlan_sound P ds ss r C x v :
 markerPlan P ds ss r C x v -> drives P ds ss r C x v.
Proof.
 intro D. induction D.
 - exact (final_drive _ _ _ H H0 H1).
 - exact (route_drive _ _ _ _ _ _ _ _ _ _ _ H IHD).
Qed.
Lemma marker_limit P ds ss r C x v :
 markerPlan P ds ss r C x v -> RegA C /\ (0<=x /\ 4*x<=4^Z.of_nat C)%Z.
Proof.
 intro T. induction T.
 - exact (conj H (proj2 (lone_range _ _ H0))).
 - exact IHT.
Qed.
Lemma marker_head k u P ds ss C x v :
 let Q:=callDate u in let r:=atDate k Q in
 let z:=zoneT ds ss [loose C v] in let w:=refill ds ss r 2 in
 7<=k -> rootLimit k Q -> rootCall k u z -> P=upperP k ->
 markerPlan P ds ss r C x v -> List.tl w<>[] ->
 resumeAt k (S u) w.
Proof.
 intros Q r z w K B H E A N. unfold w,z in *. clear w z.
 remember r as a eqn:Ar in A. revert N H. rewrite <-Ar.
 destruct A as [d a v G L F|d ds ss a rs Z0 g gf C x v row T U];intros N H.
 - exfalso;apply N;reflexivity.
 - subst a. destruct T as [(M & F & J) _].
   cbn [refill]. unfold row. unfold empty_row at 1.
   unfold coin at 1. cbn [payment brief]. rewrite <-J.
   cbn [zoneT] in H. unfold row in H. rewrite E in H |- *.
   exact (call_rest k u rs Z0 g gf _ _ K H B).
Qed.
