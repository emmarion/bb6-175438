From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e331_unit lin3e336_object.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e323_base lin3e123_chk lin3e123_tg lin3e336_piece lin3e336_rows lin3e336_front.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition labels P j := repeat (GBm 3 (2*Z.of_nat P+4) (2*Z.of_nat P+5)) j.
Definition mixed_class U P i j :=
 JOc (OAb (labels U i ++ (labels P j ++ [DBt 1 (N.of_nat P); DBt 0 1]))
   3 (2*Z.of_nat P+2) (2*Z.of_nat P+3)).
Lemma put_marks U xs gs ss : marks_ok U xs -> segsOK gs (map toSeg ss) ->
 segsOK (xs++gs) (map toSeg (labels U (length xs)++ss)).
Proof.
 intros H F. induction H as [|g xs M H IH];[exact F|].
 unfold labels in *. cbn [length repeat app map toSeg segsOK].
 exists g,(xs++gs). exact (conj eq_refl (conj M IH)).
Qed.
Lemma mixed_row U P xs ys g : 1<=P -> marks_ok U xs -> marks_ok P ys -> end_ok P g ->
 inItB (pack_row P (xs++ys) g) (toIt (mixed_class U P (length xs) (length ys))).
Proof.
 intros B X Y G. unfold pack_row,packA,mixed_class. cbn [toS toIt toOb inItB inOB].
 rewrite combined,explicit_gaps. split;[|exact G]. rewrite <- !app_assoc.
 apply put_marks;[exact X|]. rewrite app_assoc. exact (mark_segments ys P B Y).
Qed.
Lemma mixed_suffix U P xs ys g R zs :
 1<=P -> marks_ok U xs -> marks_ok P ys -> end_ok P g -> rest_classes zs R ->
 rest_classes (mixed_class U P (length xs) (length ys)::zs)
   (trailRuns xs (trailRuns ys (placed_run P g R))).
Proof.
 intros B X Y G (its & gs & h & A & F & H).
 exists (pack_row P (xs++ys) g::its),gs,h. split.
 - unfold placed_run. rewrite <- !split_trail,trailRuns_den.
   rewrite (packed_unit _ _ _ _ B), A. reflexivity.
 - split;[constructor;[exact (mixed_row U P xs ys g B X Y G)|exact F]|exact H].
Qed.
