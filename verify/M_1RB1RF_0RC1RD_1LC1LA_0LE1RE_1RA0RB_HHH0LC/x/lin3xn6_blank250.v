From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xn6_blank249 lin3xm7_l250.
Local Open Scope nat_scope.
(* lin3xn6_blank250 (written by work/lin3xn6/gen_join.py).  LEVEL 250 FROM THE BLANK TAPE, NO PREMISE: lin3xn6_blank249.twohundredfortynine_closed, then
   lin3xm7_l250.level250_from_entry. *)
Theorem twohundredfifty_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 246 244 false (lin3v05_end.Wk 247 244) dst.
Proof.
 destruct lin3xn6_blank249.twohundredfortynine_closed as (src & Start & Nx0).
 destruct (lin3xm7_l250.level250_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
