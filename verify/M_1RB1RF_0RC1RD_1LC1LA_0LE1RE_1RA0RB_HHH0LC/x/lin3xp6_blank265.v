From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xp6_blank263 lin3xo9_l265 lin3xo8_l264.
Local Open Scope nat_scope.
(* lin3xp6_blank265 (written by work/lin3xp6/gen_join.py).  LEVEL 265 FROM THE BLANK TAPE, NO PREMISE: lin3xp6_blank263.twohundredsixtythree_closed, then
   lin3xo8_l264.level264_from_entry, then lin3xo9_l265.line265_from_entry. *)
Theorem twohundredsixtyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 261 259 false (lin3v05_end.Wk 262 259) dst.
Proof.
 destruct lin3xp6_blank263.twohundredsixtythree_closed as (src & Start & Nx0).
 destruct (lin3xo8_l264.level264_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xo9_l265.line265_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
