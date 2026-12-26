From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xo3_blank259 lin3xo0_l261 lin3xn9_l260.
Local Open Scope nat_scope.
(* lin3xp6_blank261 (written by work/lin3xp6/gen_join.py).  LEVEL 261 FROM THE BLANK TAPE, NO PREMISE: lin3xo3_blank259.twohundredfiftynine_closed, then
   lin3xn9_l260.level260_from_entry, then lin3xo0_l261.line261_from_entry. *)
Theorem twohundredsixtyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 257 255 false (lin3v05_end.Wk 258 255) dst.
Proof.
 destruct lin3xo3_blank259.twohundredfiftynine_closed as (src & Start & Nx0).
 destruct (lin3xn9_l260.level260_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xo0_l261.line261_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
