From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj9_blank218 lin3xf1_l219.
Local Open Scope nat_scope.
(* lin3xj9_blank219 (written by work/lin3xj9/gen_join.py).  LEVEL 219 FROM THE BLANK TAPE, NO PREMISE: lin3xj9_blank218.twohundredeighteen_closed, then
   lin3xf1_l219.twohundrednineteen_from_entry. *)
Theorem twohundrednineteen_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 215 213 false (lin3v05_end.Wk 216 213) dst.
Proof.
 destruct lin3xj9_blank218.twohundredeighteen_closed as (src & Start & Nx0).
 destruct (lin3xf1_l219.twohundrednineteen_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
