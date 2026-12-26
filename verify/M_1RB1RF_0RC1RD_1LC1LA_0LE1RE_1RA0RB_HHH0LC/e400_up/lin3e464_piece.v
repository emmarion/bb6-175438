From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e316_cross.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e38_sz lin3e111_item lin3e331_unit lin3e336_object lin3e336_rows.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e11_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e323_base lin3e123_chk lin3e123_tg lin3e336_piece lin3e462_rows lin3e462_object lin3e337_keep lin3e464_plan lin3e340_class.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition border_read P H k R T :=
 exists it, den R 0inf=itemsV [it] (den T 0inf) /\ inItB it (toIt (border_row P H k)).
Lemma border_piece P H gs g R : 1<=P -> band_marks P gs -> mark H g ->
 border_read P H (length gs) (trailRuns gs (placed_run P g R)) R.
Proof.
 intros B M E. exists (pack_row P gs g). split.
 - unfold placed_run. rewrite <-split_trail,trailRuns_den. exact (packed_unit _ _ _ _ B).
 - unfold pack_row,packA,border_row. cbn [toS toIt toOb inItB inOB].
   rewrite combined,explicit_gaps. exact (conj (band_segments gs P B M) E).
Qed.
Lemma border_remaining d xs j g R :
 let P:=dP d in
 1<=P -> lin3e38_sz.RegSz P -> residues d -> valid_writes d xs ->
 mark (Pnx P) g ->
 border_read P (Pnx P) (length xs-j) (leftover d j xs (placed_run P g R)) R.
Proof.
 intros P B D (K & L & U) (A & V & _) E.
 assert (M:band_marks P (gapsOf P (skipn j xs))).
 { unfold band_marks,gapsOf. apply Forall_forall. intros y Y. apply in_map_iff in Y.
   destruct Y as [x [<- T]]. assert (X:In x xs).
   { rewrite <- (firstn_skipn j xs). apply in_or_app. now right. }
   rewrite Forall_forall in A,V. specialize (V x X).
   exact (band_mark P x D K (U x (A x X)) (conj (Z.le_trans _ _ _ L (proj1 V)) (proj2 V))). }
 pose proof (border_piece _ _ _ _ R B M E) as W.
 unfold gapsOf in W. rewrite length_map,length_skipn in W. exact W.
Qed.
