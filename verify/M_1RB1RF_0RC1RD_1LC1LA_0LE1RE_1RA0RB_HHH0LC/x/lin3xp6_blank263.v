From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xp6_blank262 lin3xo7_l263.
Local Open Scope nat_scope.
(* lin3xp6_blank263 (written by work/lin3xp6/gen_join.py).  LEVEL 263 FROM THE BLANK TAPE, NO PREMISE: lin3xp6_blank262.twohundredsixtytwo_closed, then
   lin3xo7_l263.level263_from_entry. *)
Theorem twohundredsixtythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 259 257 false (lin3v05_end.Wk 260 257) dst.
Proof.
 destruct lin3xp6_blank262.twohundredsixtytwo_closed as (src & Start & Nx0).
 destruct (lin3xo7_l263.level263_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
