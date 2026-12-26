From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xn6_blank247 lin3xm9_l249 lin3xm6_l248.
Local Open Scope nat_scope.
(* lin3xn6_blank249 (written by work/lin3xn6/gen_join.py).  LEVEL 249 FROM THE BLANK TAPE, NO PREMISE: lin3xn6_blank247.twohundredfortyseven_closed, then
   lin3xm6_l248.level248_from_entry, then lin3xm9_l249.line249_from_entry. *)
Theorem twohundredfortynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 245 243 false (lin3v05_end.Wk 246 243) dst.
Proof.
 destruct lin3xn6_blank247.twohundredfortyseven_closed as (src & Start & Nx0).
 destruct (lin3xm6_l248.level248_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xm9_l249.line249_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
