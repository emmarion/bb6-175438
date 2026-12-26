From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xr9_blank279 lin3exe_line281 lin3xr2_l280.
Local Open Scope nat_scope.
(* lin3xr9_blank281 (written by work/lin3xr9/gen_join.py).  LEVEL 281 FROM THE BLANK TAPE, NO PREMISE: lin3xr9_blank279.twohundredseventynine_closed, then
   lin3xr2_l280.level280_from_entry, then lin3exe_line281.line281_from_entry. *)
Theorem twohundredeightyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 277 275 false (lin3v05_end.Wk 278 275) dst.
Proof.
 destruct lin3xr9_blank279.twohundredseventynine_closed as (src & Start & Nx0).
 destruct (lin3xr2_l280.level280_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3exe_line281.line281_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
