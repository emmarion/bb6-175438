From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e323_land lin3e111_item lin3e331_unit lin3e336_object lin3e336_rows.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e11_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e323_base lin3e123_chk lin3e123_tg lin3e336_piece lin3e461_rows lin3e462_plan lin3e462_rows lin3e462_object lin3e337_keep lin3e338_segment.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition band_read P k R T :=
 exists it, den R 0inf=itemsV [it] (den T 0inf) /\ inItB it (toIt (band_row P k)).
Lemma band_piece P gs g R : 1<=P -> band_marks P gs -> wide_end_ok P g ->
 band_read P (length gs) (trailRuns gs (placed_run P g R)) R.
Proof.
 intros B M E. exists (pack_row P gs g). split.
 - unfold placed_run. rewrite <-split_trail,trailRuns_den. exact (packed_unit _ _ _ _ B).
 - exact (band_match P gs g B M E).
Qed.
Lemma add_band P j R T base xs :
 band_read P j R T -> SectionR xs T base -> SectionR (band_row P j::xs) R base.
Proof.
 intros (it & D & F) (its & A & B). exists (it::its).
 split; [rewrite D,A;destruct it;reflexivity|constructor;assumption].
Qed.
Lemma keep_band d r xs R j :
 let P:=dP d in
 1<=P -> length (row_gaps d r xs)=length xs ->
 band_marks P (row_gaps d r xs) -> wide_end_ok P (row_pay d r xs) ->
 band_read P (length xs-j)
   (leftover d j (fresh_prefix d r xs) (placed_run P (row_pay d r xs) R)) R.
Proof.
 intros P B L M E.
 assert (H:band_marks P (skipn j (row_gaps d r xs))).
 { unfold band_marks in *. rewrite Forall_forall in M |- *. intros x X. apply M.
   rewrite <- (firstn_skipn j (row_gaps d r xs)). apply in_or_app. now right. }
 pose proof (band_piece _ _ _ R B H E) as W. rewrite length_skipn,L in W.
 unfold row_gaps,gapsOf in W. rewrite skipn_map in W. exact W.
Qed.
