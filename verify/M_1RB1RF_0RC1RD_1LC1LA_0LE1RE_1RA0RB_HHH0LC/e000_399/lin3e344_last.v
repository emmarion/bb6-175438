From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e323_base lin3e319_cut lin3e336_rows lin3e336_front lin3e316_place lin3e340_item lin3e342_mix lin3e344_train lin3e344_word lin3e341_actual lin3e341_stored lin3e343_return lin3e340_class lin3e257_budget lin3e41_tow.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Charges P (v:lin3e257_budget.fields) :=
 let '(_,_,x,y):=v in
 match x,y with Some a,Some b=>end_high P a /\ frozen_high P b | _,_=>False end.
Lemma high_head d ys H a b :
 InvLd d (ys,H,Some a,Some b) -> H=(6*LpF (dP d))%N.
Proof. intros [_ [E _]]. exact E. Qed.
Lemma last_rows U P xs G ys a b Rt :
 1<=P -> marks_ok U xs -> mark P G -> marks_ok P ys ->
 length xs=10 -> length ys=5 -> end_high P a -> frozen_high P b ->
 rest_classes last_one Rt ->
 rest_classes (high_item U P 10 6::high_word P::last_one)
  (trailRuns (xs++[G]) (trailRuns (ys++[(6*LpF P)%N])
   (runsA P (Some a) (runsB P (Some b) Rt)))).
Proof.
 intros B X M Y N W A F Z0.
 assert (T:marks_ok P (G::ys)) by (constructor;assumption).
 pose proof (put_train _ _ _ _ _ _ _ B X T A (put_word _ _ _ _ F Z0)) as E.
 cbn [length] in E. rewrite N,W,one_mark in E.
 rewrite !split_trail. exact E.
Qed.
Local Opaque marks_ok mark high_word high_item rest_classes behind.
Theorem ends_paid st es ts top Rt :
 PaidBack st es ts top -> Charges (PL 5 3) top -> rest_classes last_one Rt ->
 rest_classes final_three (behind row5 es st ts 14 Rt).
Proof.
 intros [[-> (xs & G & ys & H & a & b & -> & -> & <- & L & M & X & Y & V)] W] [A F] Z0.
 pose proof (high_head high5 ys H a b (proj1 (proj2 (proj2 V)))) as E.
 rewrite unpack_two,E,identify120,identify119. change (dP high5) with (PL 5 3).
 assert (B:1<=PL 5 3) by (pose proof (proj1 (regPL 5 3 ltac:(clear;lia)));lia).
 exact (last_rows _ _ _ _ _ _ _ _ B X W Y
  ltac:(unfold gapsOf;rewrite length_map,length_skipn,L;reflexivity)
  ltac:(unfold gapsOf;rewrite length_map;exact M) A F Z0).
Qed.
