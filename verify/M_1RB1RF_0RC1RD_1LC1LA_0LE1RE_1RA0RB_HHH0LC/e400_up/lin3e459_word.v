From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_full.
Import ListNotations.
From L3 Require Import lin3e330_generate lin3e51_sweepv lin3e111_item lin3e123_tg lin3e123_chk lin3e333_frozen lin3e334_value lin3e335_after lin3e131_fz lin3e459_msg lin3e130_cy lin3e107_cfold.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition place6 := placed_at 6 6964 1739 6972 1741.
Definition old_gap6 := fast_after 6 6964 1739 6972 1741.
Definition old_obj6 := OB (fsize 6) (fgap 6 6972 1741 place6).
Lemma word_cost : fzOK (N.to_nat 125603).
Proof. apply (fzbN_ok _ 9). vm_compute. reflexivity. Qed.
Lemma word_gap : gapb old_gap6 3 502420 502421=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma class_B p g q rho lo hi : p=N.to_nat q -> gapb g rho lo hi=true ->
 inItB (XO (OB p g)) (toIt (JOc (OBb q rho lo hi))).
Proof. intros E H. split;[exact E|exact (gapb_ok _ _ _ _ H)]. Qed.
Local Opaque fgap fast_after.
Lemma fits_word : inItB (XO old_obj6) (toIt word6).
Proof.
 unfold old_obj6,word6,place6. apply class_B.
 - vm_compute. reflexivity.
 - rewrite <-after_eq by lia. exact word_gap.
Qed.
Lemma old_word ka h f w R :
 frozenM ka (h+2) (S f) w (den R 0inf) =
 itemsV [XO (OB (fsize ka) (fgap ka h f w))] (den R 0inf).
Proof.
 rewrite lin3e330_generate.start_den. apply frozen_obj.
Qed.
Theorem pass_word s : fitsT s (toT after3) ->
 exists dst, fitsT dst (toT after_word) /\
 StepOKC s (itemsV [XO old_obj6]) (ilen [XO old_obj6]) dst.
Proof.
 intro H. assert (P:Forall fzI [word6]) by (constructor;[exact word_cost|constructor]).
 assert (F:Forall2 inItB [XO old_obj6] (map toIt [word6])) by (constructor;[exact fits_word|constructor]).
 destruct (TG_fold _ _ _ (cchk_ok _ _ _ word_test P) _ _ F H) as (dst & V & M).
 exists dst. split;[exact M|]. exact (sweep_lawCY _ _ _ V).
Qed.
