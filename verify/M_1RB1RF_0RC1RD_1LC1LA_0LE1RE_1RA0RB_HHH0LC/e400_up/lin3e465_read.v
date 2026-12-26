From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e257_gate lin3e316_cross.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e336_rows.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e336_piece lin3e462_rows lin3e337_keep lin3e465_bounds lin3e465_paid lin3e462_piece lin3e461_class lin3e38_sz.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Lemma read_paid d r b Rt tail j :
 let P:=dP d in
 1<=P -> RegSz P -> residues d -> pay_band d r b ->
 paid_front d r b Rt tail ->
 exists xs g, length xs=b /\ valid_writes d xs /\ Firstd d (scaleR d r) xs /\
 Rt=trailRuns (gapsOf P xs) (placed_run P g tail) /\
 band_read P (b-j) (leftover d j xs (placed_run P g tail)) tail.
Proof.
 intros P B D (K & L & U) E (xs & Len & V & F & Mod & A).
 set (g:=Z.to_N (outR d r b-tollL P)).
 exists xs,g. split;[exact Len|]. split;[exact V|]. split;[exact F|]. split;[exact A|].
 destruct V as (Res & Bounds & _).
 assert (M:band_marks P (gapsOf P (skipn j xs))).
 { unfold band_marks,gapsOf. apply Forall_forall. intros y Y. apply in_map_iff in Y.
   destruct Y as [x [<- T]]. assert (X:In x xs).
   { rewrite <- (firstn_skipn j xs). apply in_or_app. now right. }
   rewrite Forall_forall in Res,Bounds. specialize (Bounds x X).
   exact (band_mark P x D K (U x (Res x X)) (conj (Z.le_trans _ _ _ L (proj1 Bounds)) (proj2 Bounds))). }
 pose proof (band_piece _ _ g tail B M (wide_end P _ D K (U _ Mod) E)) as W.
 unfold gapsOf in W. rewrite length_map,length_skipn,Len in W. exact W.
Qed.
