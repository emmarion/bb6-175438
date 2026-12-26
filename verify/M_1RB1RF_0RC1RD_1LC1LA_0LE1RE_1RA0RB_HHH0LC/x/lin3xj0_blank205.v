From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj0_blank203 lin3xh9_l205 lin3xh8_l204.
Local Open Scope nat_scope.
(* lin3xj0_blank205 (written by work/lin3xj0/gen_join.py).  LEVEL 205 FROM THE BLANK TAPE, NO PREMISE: lin3xj0_blank203.twohundredthree_closed, then
   lin3xh8_l204.level204_from_entry, then lin3xh9_l205.line205_from_entry. *)
Theorem twohundredfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 201 199 false (lin3v05_end.Wk 202 199) dst.
Proof.
 destruct lin3xj0_blank203.twohundredthree_closed as (src & Start & Nx0).
 destruct (lin3xh8_l204.level204_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xh9_l205.line205_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
