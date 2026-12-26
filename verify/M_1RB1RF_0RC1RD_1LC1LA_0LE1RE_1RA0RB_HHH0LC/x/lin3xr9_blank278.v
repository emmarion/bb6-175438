From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xr9_blank277 lin3xp0_l278.
Local Open Scope nat_scope.
(* lin3xr9_blank278 (written by work/lin3xr9/gen_join.py).  LEVEL 278 FROM THE BLANK TAPE, NO PREMISE: lin3xr9_blank277.twohundredseventyseven_closed, then
   lin3xp0_l278.level278_from_entry. *)
Theorem twohundredseventyeight_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 274 272 false (lin3v05_end.Wk 275 272) dst.
Proof.
 destruct lin3xr9_blank277.twohundredseventyseven_closed as (src & Start & Nx0).
 destruct (lin3xp0_l278.level278_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
