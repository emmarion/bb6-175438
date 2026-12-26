From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xr0_blank273 lin3xp7_l274.
Local Open Scope nat_scope.
(* lin3xr0_blank274 (written by work/lin3xr0/gen_join.py).  LEVEL 274 FROM THE BLANK TAPE, NO PREMISE: lin3xr0_blank273.twohundredseventythree_closed, then
   lin3xp7_l274.level274_from_entry. *)
Theorem twohundredseventyfour_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 270 268 false (lin3v05_end.Wk 271 268) dst.
Proof.
 destruct lin3xr0_blank273.twohundredseventythree_closed as (src & Start & Nx0).
 destruct (lin3xp7_l274.level274_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
