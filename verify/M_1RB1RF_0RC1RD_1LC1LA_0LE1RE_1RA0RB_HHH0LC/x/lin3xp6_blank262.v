From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xp6_blank261 lin3xf1_l262.
Local Open Scope nat_scope.
(* lin3xp6_blank262 (written by work/lin3xp6/gen_join.py).  LEVEL 262 FROM THE BLANK TAPE, NO PREMISE: lin3xp6_blank261.twohundredsixtyone_closed, then
   lin3xf1_l262.twohundredsixtytwo_from_entry. *)
Theorem twohundredsixtytwo_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 258 256 false (lin3v05_end.Wk 259 256) dst.
Proof.
 destruct lin3xp6_blank261.twohundredsixtyone_closed as (src & Start & Nx0).
 destruct (lin3xf1_l262.twohundredsixtytwo_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
