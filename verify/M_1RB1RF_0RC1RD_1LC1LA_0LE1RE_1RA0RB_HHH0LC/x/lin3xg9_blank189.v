From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg5_blank187 lin3xf4_l189 lin3xd8_l188.
Local Open Scope nat_scope.
(* lin3xg9_blank189 (written by work/lin3xg9/gen_join.py).  LEVEL 189 FROM THE BLANK TAPE, NO PREMISE: lin3xg5_blank187.onehundredeightyseven_closed, then
   lin3xd8_l188.level188_from_entry, then lin3xf4_l189.line189_from_entry. *)
Theorem onehundredeightynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 185 183 false (lin3v05_end.Wk 186 183) dst.
Proof.
 destruct lin3xg5_blank187.onehundredeightyseven_closed as (src & Start & Nx0).
 destruct (lin3xd8_l188.level188_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xf4_l189.line189_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
