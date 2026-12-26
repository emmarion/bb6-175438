From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xs0_blank282 lin3xr5_l283.
Local Open Scope nat_scope.
(* lin3xs0_blank283 (written by work/lin3xs0/gen_join.py).  LEVEL 283 FROM THE BLANK TAPE, NO PREMISE: lin3xs0_blank282.twohundredeightytwo_closed, then
   lin3xr5_l283.level283_from_entry. *)
Theorem twohundredeightythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 279 277 false (lin3v05_end.Wk 280 277) dst.
Proof.
 destruct lin3xs0_blank282.twohundredeightytwo_closed as (src & Start & Nx0).
 destruct (lin3xr5_l283.level283_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
