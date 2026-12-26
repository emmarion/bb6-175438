From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xs0_blank283 lin3xr7_l285 lin3xr6_l284.
Local Open Scope nat_scope.
(* lin3xs0_blank285 (written by work/lin3xs0/gen_join.py).  LEVEL 285 FROM THE BLANK TAPE, NO PREMISE: lin3xs0_blank283.twohundredeightythree_closed, then
   lin3xr6_l284.level284_from_entry, then lin3xr7_l285.line285_from_entry. *)
Theorem twohundredeightyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 281 279 false (lin3v05_end.Wk 282 279) dst.
Proof.
 destruct lin3xs0_blank283.twohundredeightythree_closed as (src & Start & Nx0).
 destruct (lin3xr6_l284.level284_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xr7_l285.line285_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
