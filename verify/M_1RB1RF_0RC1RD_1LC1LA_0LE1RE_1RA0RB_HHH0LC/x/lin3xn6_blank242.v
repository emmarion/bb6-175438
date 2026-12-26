From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xm3_blank241 lin3xm8_l242.
Local Open Scope nat_scope.
(* lin3xn6_blank242 (written by work/lin3xn6/gen_join.py).  LEVEL 242 FROM THE BLANK TAPE, NO PREMISE: lin3xm3_blank241.twohundredfortyone_closed, then
   lin3xm8_l242.level242_from_entry. *)
Theorem twohundredfortytwo_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 238 236 false (lin3v05_end.Wk 239 236) dst.
Proof.
 destruct lin3xm3_blank241.twohundredfortyone_closed as (src & Start & Nx0).
 destruct (lin3xm8_l242.level242_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
