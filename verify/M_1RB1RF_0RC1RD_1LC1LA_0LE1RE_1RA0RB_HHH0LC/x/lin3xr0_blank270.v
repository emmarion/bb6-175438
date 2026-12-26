From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xq0_blank269 lin3xp8_l270.
Local Open Scope nat_scope.
(* lin3xr0_blank270 (written by work/lin3xr0/gen_join.py).  LEVEL 270 FROM THE BLANK TAPE, NO PREMISE: lin3xq0_blank269.twohundredsixtynine_closed, then
   lin3xp8_l270.level270_from_entry. *)
Theorem twohundredseventy_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 266 264 false (lin3v05_end.Wk 267 264) dst.
Proof.
 destruct lin3xq0_blank269.twohundredsixtynine_closed as (src & Start & Nx0).
 destruct (lin3xp8_l270.level270_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
