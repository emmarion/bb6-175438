From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xr9_blank275 lin3xq8_l277 lin3xq3_l276.
Local Open Scope nat_scope.
(* lin3xr9_blank277 (written by work/lin3xr9/gen_join.py).  LEVEL 277 FROM THE BLANK TAPE, NO PREMISE: lin3xr9_blank275.twohundredseventyfive_closed, then
   lin3xq3_l276.level276_from_entry, then lin3xq8_l277.line277_from_entry. *)
Theorem twohundredseventyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 273 271 false (lin3v05_end.Wk 274 271) dst.
Proof.
 destruct lin3xr9_blank275.twohundredseventyfive_closed as (src & Start & Nx0).
 destruct (lin3xq3_l276.level276_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xq8_l277.line277_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
