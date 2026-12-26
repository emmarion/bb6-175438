From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e323_land lin3e111_item lin3e336_object lin3e336_rows.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e11_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e336_piece lin3e336_front lin3e123_tg lin3e123_chk lin3e337_keep.
Local Open Scope nat_scope.
Definition SectionR xs R base :=
 exists its, den R 0inf = itemsV its (den base 0inf) /\ Forall2 inItB its (map toIt xs).
Lemma prepend P j R T base xs :
 StepRow P j R T -> SectionR xs T base -> SectionR (row_class P j::xs) R base.
Proof.
 intros (it & D & F) (its & A & B). exists (it::its).
 split; [rewrite D,A;destruct it;reflexivity|constructor;assumption].
Qed.
Lemma continue_with xs ys R T :
 SectionR xs R T -> rest_classes ys T -> rest_classes (xs++ys) R.
Proof.
 intros (a & D & F) (b & gs & g & E & H & J).
 exists (a++b),gs,g. split.
 - rewrite D,E,<-itemsV_app,app_assoc. reflexivity.
 - rewrite map_app. exact (conj (Forall2_app F H) J).
Qed.
Lemma keep_piece d r xs R j :
 let P:=dP d in
 1<=P -> length (row_gaps d r xs)=length xs ->
 marks_ok P (row_gaps d r xs) -> end_ok P (row_pay d r xs) ->
 StepRow P (length xs-j)
   (leftover d j (fresh_prefix d r xs) (placed_run P (row_pay d r xs) R)) R.
Proof.
 intros P B L M E.
 assert (H:marks_ok P (skipn j (row_gaps d r xs))).
 { unfold marks_ok in *. rewrite Forall_forall in M |- *. intros x X. apply M.
   rewrite <- (firstn_skipn j (row_gaps d r xs)). apply in_or_app. now right. }
 pose proof (piece _ _ _ R B H E) as W. rewrite length_skipn,L in W.
 unfold row_gaps,gapsOf in W. rewrite skipn_map in W. exact W.
Qed.
