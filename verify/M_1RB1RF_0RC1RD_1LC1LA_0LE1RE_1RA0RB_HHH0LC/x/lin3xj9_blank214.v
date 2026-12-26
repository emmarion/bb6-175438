From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj9_blank213 lin3xi7_l214.
Local Open Scope nat_scope.
(* lin3xj9_blank214 (written by work/lin3xj9/gen_join.py).  LEVEL 214 FROM THE BLANK TAPE, NO PREMISE: lin3xj9_blank213.twohundredthirteen_closed, then
   lin3xi7_l214.level214_from_entry. *)
Theorem twohundredfourteen_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 210 208 false (lin3v05_end.Wk 211 208) dst.
Proof.
 destruct lin3xj9_blank213.twohundredthirteen_closed as (src & Start & Nx0).
 destruct (lin3xi7_l214.level214_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
