From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xr9_blank278 lin3xr1_l279.
Local Open Scope nat_scope.
(* lin3xr9_blank279 (written by work/lin3xr9/gen_join.py).  LEVEL 279 FROM THE BLANK TAPE, NO PREMISE: lin3xr9_blank278.twohundredseventyeight_closed, then
   lin3xr1_l279.level279_from_entry. *)
Theorem twohundredseventynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 275 273 false (lin3v05_end.Wk 276 273) dst.
Proof.
 destruct lin3xr9_blank278.twohundredseventyeight_closed as (src & Start & Nx0).
 destruct (lin3xr1_l279.level279_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
