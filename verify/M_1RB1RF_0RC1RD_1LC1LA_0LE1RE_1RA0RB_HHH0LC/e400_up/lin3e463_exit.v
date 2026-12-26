From BusyCoq Require TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_inv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e83_law lin3e111_item lin3e123_tg lin3e123_chk lin3e457_open lin3e458_shape lin3e459_join lin3e459_word lin3e459_msg lin3e130_cy lin3e460_exit lin3e463_origin lin3e463_exact lin3e462_plan lin3e462_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition swept_rows6 base :=
 exists R Rt g its more, old6 Rt place6 R /\
 (3*Z.of_nat g=14-tokJ 6 7844 2)%Z /\
 at_row6 Rt=itemsV its (trailR (pending6 entryGap) (den Rt 0inf)) /\
 den R 0inf=itemsV more (den base 0inf) /\ Forall2 inItB more (map toIt rows6) /\
 reaches6 after_rows (den base 0inf) (total6 g its+Z.of_nat (ilen more)).
Local Opaque place6 paid6 old_obj6.
Theorem sweep_stored6 base src : c0 -[tm]->+ src -> saved6 base src -> swept_rows6 base.
Proof.
 intros Path S.
 destruct (stored_pinch6 base src S) as (c & Rt & R & Near & Old & Pre & End).
 destruct (first_two6 c Rt (progress_trans _ _ _ _ Path Pre) End) as (g & D & E).
 destruct (run434 Rt _ E) as (its & Eq & _ & Walk).
 assert (H:reaches6 after_word (den R 0inf) (total6 g its)).
 { unfold total6,paid_tags6,paid_items6. exact (cross_word6 Rt R _ (proj1 Old) Walk). }
 destruct (through_rows R base _ Near H) as (more & Den & Fits & Run).
 exists R,Rt,g,its,more. exact (conj Old (conj D (conj Eq (conj Den (conj Fits Run))))).
Qed.
