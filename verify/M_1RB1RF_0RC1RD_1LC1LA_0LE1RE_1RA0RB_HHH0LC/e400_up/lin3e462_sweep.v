From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e111_item lin3e123_tg lin3e123_chk lin3e459_join lin3e459_msg lin3e130_cy lin3e462_plan lin3e338_segment.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma all_free : Forall fzI rows6.
Proof.
 unfold rows6. constructor;[exact I|]. apply Forall_forall. intros it H.
 apply repeat_spec in H. subst it. exact I.
Qed.
Lemma pass_rows its :
 Forall2 inItB its (map toIt rows6) ->
 forall s, fitsT s (toT after_word) ->
 exists dst, fitsT dst (toT after_rows) /\ StepOKC s (itemsV its) (ilen its) dst.
Proof.
 intros M s H.
 destruct (TG_fold _ _ _ (cchk_ok _ _ _ plan_rows all_free) _ _ M H) as (dst & V & G).
 exists dst. split;[exact G|]. exact (sweep_lawCY _ _ _ V).
Qed.
Theorem through_rows R base total :
 SectionR rows6 R base -> reaches6 after_word (den R 0inf) total ->
 exists its, den R 0inf=itemsV its (den base 0inf) /\ Forall2 inItB its (map toIt rows6) /\
 reaches6 after_rows (den base 0inf) (total+Z.of_nat (ilen its)).
Proof.
 intros (its & D & M) E. exists its. split;[exact D|]. split;[exact M|].
 rewrite D in E. exact (consume _ _ _ _ _ _ (pass_rows its M) E).
Qed.
