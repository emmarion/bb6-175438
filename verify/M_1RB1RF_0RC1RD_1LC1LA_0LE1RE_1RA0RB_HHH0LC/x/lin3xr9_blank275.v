From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xr0_blank274 lin3xq7_l275.
Local Open Scope nat_scope.
(* lin3xr9_blank275 (written by work/lin3xr9/gen_join.py).  LEVEL 275 FROM THE BLANK TAPE, NO PREMISE: lin3xr0_blank274.twohundredseventyfour_closed, then
   lin3xq7_l275.level275_from_entry. *)
Theorem twohundredseventyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 271 269 false (lin3v05_end.Wk 272 269) dst.
Proof.
 destruct lin3xr0_blank274.twohundredseventyfour_closed as (src & Start & Nx0).
 destruct (lin3xq7_l275.level275_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
