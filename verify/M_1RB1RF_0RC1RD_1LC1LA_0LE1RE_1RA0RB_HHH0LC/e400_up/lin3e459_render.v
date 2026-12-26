From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e107_cfold lin3e108_l1s lin3e111_item lin3e123_chk lin3e123_tg lin3e130_cy lin3e331_pack lin3e332_append lin3e452_place lin3e457_open lin3e457_read lin3e458_defs lin3e458_eq lin3e458_shape lin3e458_table lin3e92_inv lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e111_item lin3e123_tg lin3e123_chk lin3e9_inv lin3e108_l1s lin3e331_pack lin3e332_append lin3e457_open lin3e458_defs lin3e458_eq lin3e458_shape lin3e458_table lin3e457_read lin3e452_place lin3e130_cy lin3e107_cfold.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fit_extended pre os g gs xs :
 (match extended6 g (pack 6 pre os) with
  | Some ks => kobsb ks xs | None => false end) = true ->
 exists ks, pack 6 pre (os++[OFull (g,gs)])=Some (ks,gs) /\ kobsb ks xs=true.
Proof.
 unfold extended6. destruct (pack 6 pre os) as [[ks tail]|] eqn:E;[|discriminate].
 intro H. eexists. exact (conj (pack_last 6 os pre ks tail g gs E) H).
Qed.
Local Opaque pack lin3e451_plan.six_plan first6 ahead named_walk last_gap kobsb GsT.
Lemma rendered6 :
 exists ks, pack 6 (GsT 6 7842 4 frontGap) emitted6=Some (ks,pending6 entryGap) /\
 kobsb ks first6=true.
Proof.
 unfold emitted6. rewrite six_lead,remaining6.
 apply fit_extended. rewrite <-packed6_eq. exact whole_table.
Qed.
Theorem pass434 s R : fitsT s (toT input6) ->
 exists its dst, fitsT dst (toT output6) /\
 remaining_side 6 7842 4 frontGap (runsL 6 emitted6 R) =
 itemsV its (trailR (pending6 entryGap) (den R 0inf)) /\
 StepOKC s (itemsV its) (ilen its) dst.
Proof.
 intro H. destruct rendered6 as (ks & P & X).
 exists (letters ks). exact (sweep_generated 6 7842 4 frontGap emitted6 R ks _ _
   s _ _ ltac:(lia) ltac:(unfold expOK;vm_compute;discriminate) P X classes_free classes_fold H).
Qed.
