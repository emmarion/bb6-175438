From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e111_item lin3e123_tg lin3e123_chk lin3e130_cy.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma sweep_one t t' cls it :
 cchk t [cls]=Some t' -> fzI cls -> inItB it (toIt cls) ->
 forall s, fitsT s (toT t) ->
 exists dst, fitsT dst (toT t') /\ StepOKC s (itemsV [it]) (ilen [it]) dst.
Proof.
 intros E C M s H.
 assert (P:Forall fzI [cls]) by (constructor;assumption||constructor).
 assert (F:Forall2 inItB [it] (map toIt [cls])) by (constructor;[exact M|constructor]).
 destruct (TG_fold _ _ _ (cchk_ok _ _ _ E P) _ _ F H) as (dst & V & G).
 exists dst. split;[exact G|]. exact (sweep_lawCY _ _ _ V).
Qed.
