From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xr0_blank271 lin3xq2_l273 lin3xq1_l272.
Local Open Scope nat_scope.
(* lin3xr0_blank273 (written by work/lin3xr0/gen_join.py).  LEVEL 273 FROM THE BLANK TAPE, NO PREMISE: lin3xr0_blank271.twohundredseventyone_closed, then
   lin3xq1_l272.level272_from_entry, then lin3xq2_l273.line273_from_entry. *)
Theorem twohundredseventythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 269 267 false (lin3v05_end.Wk 270 267) dst.
Proof.
 destruct lin3xr0_blank271.twohundredseventyone_closed as (src & Start & Nx0).
 destruct (lin3xq1_l272.level272_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xq2_l273.line273_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
