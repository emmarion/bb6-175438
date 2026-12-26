From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xn6_blank242 lin3xh3_l243.
Local Open Scope nat_scope.
(* lin3xn6_blank243 (written by work/lin3xn6/gen_join.py).  LEVEL 243 FROM THE BLANK TAPE, NO PREMISE: lin3xn6_blank242.twohundredfortytwo_closed, then
   lin3xh3_l243.twohundredfortythree_from_entry. *)
Theorem twohundredfortythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 239 237 false (lin3v05_end.Wk 240 237) dst.
Proof.
 destruct lin3xn6_blank242.twohundredfortytwo_closed as (src & Start & Nx0).
 destruct (lin3xh3_l243.twohundredfortythree_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
