From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xn6_blank246 lin3xn0_l247.
Local Open Scope nat_scope.
(* lin3xn6_blank247 (written by work/lin3xn6/gen_join.py).  LEVEL 247 FROM THE BLANK TAPE, NO PREMISE: lin3xn6_blank246.twohundredfortysix_closed, then
   lin3xn0_l247.level247_from_entry. *)
Theorem twohundredfortyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 243 241 false (lin3v05_end.Wk 244 241) dst.
Proof.
 destruct lin3xn6_blank246.twohundredfortysix_closed as (src & Start & Nx0).
 destruct (lin3xn0_l247.level247_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
