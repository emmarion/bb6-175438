From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg5_blank182 lin3xd8_l183.
Local Open Scope nat_scope.
(* lin3xg5_blank183 (written by work/lin3xg5/gen_join.py).  LEVEL 183 FROM THE BLANK TAPE, NO PREMISE: lin3xg5_blank182.onehundredeightytwo_closed, then
   lin3xd8_l183.level183_from_entry. *)
Theorem onehundredeightythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 179 177 false (lin3v05_end.Wk 180 177) dst.
Proof.
 destruct lin3xg5_blank182.onehundredeightytwo_closed as (src & Start & Nx0).
 destruct (lin3xd8_l183.level183_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
