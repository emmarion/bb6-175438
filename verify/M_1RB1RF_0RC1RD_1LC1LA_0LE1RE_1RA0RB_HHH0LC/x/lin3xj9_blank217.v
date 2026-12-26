From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj9_blank215 lin3xj3_l217 lin3xj5_l216.
Local Open Scope nat_scope.
(* lin3xj9_blank217 (written by work/lin3xj9/gen_join.py).  LEVEL 217 FROM THE BLANK TAPE, NO PREMISE: lin3xj9_blank215.twohundredfifteen_closed, then
   lin3xj5_l216.level216_from_entry, then lin3xj3_l217.line217_from_entry. *)
Theorem twohundredseventeen_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 213 211 false (lin3v05_end.Wk 214 211) dst.
Proof.
 destruct lin3xj9_blank215.twohundredfifteen_closed as (src & Start & Nx0).
 destruct (lin3xj5_l216.level216_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xj3_l217.line217_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
