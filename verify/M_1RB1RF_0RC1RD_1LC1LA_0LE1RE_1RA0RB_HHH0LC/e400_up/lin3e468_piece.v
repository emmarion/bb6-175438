From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e331_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e323_base lin3e336_piece lin3e336_rows lin3e340_item lin3e338_segment lin3e51_sweepv lin3e111_item lin3e336_object lin3e344_train lin3e344_word lin3e344_last lin3e468_join.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition last_classes U P := [high_item U P 24 6; high_word P].
Lemma group_two U P xs ys a b R :
 1<=P -> marks_ok U xs -> marks_ok P ys -> end_high P a -> frozen_high P b ->
 SectionR [high_item U P (length xs) (length ys); high_word P]
   (trailRuns xs (trailRuns ys (placed_run P a (runsB P (Some b) R)))) R.
Proof.
 intros B X Y A F.
 exists [pack_row P (xs++ys) a;XO (OB (2*P+3) b)].
 split.
 - unfold placed_run. rewrite <- !split_trail,trailRuns_den.
   rewrite (packed_unit _ _ _ _ B),den_word. reflexivity.
 - constructor;[exact (high_class U P xs ys a B X Y A)|].
   constructor;[split;[symmetry;apply Nat2N.id|exact F]|constructor].
Qed.
Theorem last_piece U P top base R :
 1<=P -> last_shape U P top base R -> Charges P top ->
 SectionR (last_classes U P) base R.
Proof.
 intros B (xs & G & ys & a & b & N & M & X & K & Y & -> & ->) [A F].
 assert (T:marks_ok P (G::ys)) by (constructor;assumption).
 pose proof (group_two _ _ _ _ _ _ R B X T A F) as H.
 cbn [length] in H. rewrite N,M,one_mark in H.
 rewrite !split_trail. exact H.
Qed.
