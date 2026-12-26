From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e111_item lin3e123_tg lin3e123_chk lin3e459_join lin3e130_cy lin3e462_plan lin3e464_plan lin3e465_two lin3e462_piece lin3e338_segment lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition higher_rows := [band_row (PL 6 2) 19;band_row (PL 6 2) 74].
Definition after_high : cst := (KV,1,3,35580127%N,999992422%Z).
Lemma high_test : cchk after_border higher_rows=Some after_high.
Proof. vm_compute. reflexivity. Qed.
Lemma pair_section P j b R T :
 two_rows P j b R T -> SectionR [band_row P j;band_row P (b-j)] R T.
Proof.
 intros (tail & A & B). exact (add_band _ _ _ _ _ _ A
   (add_band _ _ _ _ _ [] B (ex_intro _ [] (conj eq_refl (Forall2_nil _))))).
Qed.
Lemma run_section t t' cls its :
 cchk t cls=Some t' -> Forall fzI cls -> Forall2 inItB its (map toIt cls) ->
 forall s, fitsT s (toT t) ->
 exists dst, fitsT dst (toT t') /\ StepOKC s (itemsV its) (ilen its) dst.
Proof.
 intros E B M s H.
 destruct (TG_fold _ _ _ (cchk_ok _ _ _ E B) _ _ M H) as (dst & V & G).
 exists dst. split;[exact G|]. exact (sweep_lawCY _ _ _ V).
Qed.
Theorem apply_section t t' cls R T total :
 cchk t cls=Some t' -> Forall fzI cls -> SectionR cls R T ->
 reaches6 t (den R 0inf) total ->
 exists its, den R 0inf=itemsV its (den T 0inf) /\ Forall2 inItB its (map toIt cls) /\
 reaches6 t' (den T 0inf) (total+Z.of_nat (ilen its)).
Proof.
 intros C B (its & D & M) E. exists its. split;[exact D|]. split;[exact M|].
 rewrite D in E. exact (consume _ _ _ _ _ _ (run_section _ _ _ _ C B M) E).
Qed.
