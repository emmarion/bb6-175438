From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg9_blank189 lin3xd8_l190.
Local Open Scope nat_scope.
(* lin3xg9_blank190 (written by work/lin3xg9/gen_join.py).  LEVEL 190 FROM THE BLANK TAPE, NO PREMISE: lin3xg9_blank189.onehundredeightynine_closed, then
   lin3xd8_l190.level190_from_entry. *)
Theorem onehundredninety_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 186 184 false (lin3v05_end.Wk 187 184) dst.
Proof.
 destruct lin3xg9_blank189.onehundredeightynine_closed as (src & Start & Nx0).
 destruct (lin3xd8_l190.level190_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
