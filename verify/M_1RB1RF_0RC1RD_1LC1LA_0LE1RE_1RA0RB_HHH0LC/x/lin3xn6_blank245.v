From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xn6_blank243 lin3xf3_line245 lin3xm4_l244.
Local Open Scope nat_scope.
(* lin3xn6_blank245 (written by work/lin3xn6/gen_join.py).  LEVEL 245 FROM THE BLANK TAPE, NO PREMISE: lin3xn6_blank243.twohundredfortythree_closed, then
   lin3xm4_l244.level244_from_entry, then lin3xf3_line245.line245_from_entry. *)
Theorem twohundredfortyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 241 239 false (lin3v05_end.Wk 242 239) dst.
Proof.
 destruct lin3xn6_blank243.twohundredfortythree_closed as (src & Start & Nx0).
 destruct (lin3xm4_l244.level244_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xf3_line245.line245_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
