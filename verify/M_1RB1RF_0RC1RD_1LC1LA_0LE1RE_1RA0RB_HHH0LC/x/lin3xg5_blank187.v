From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg5_blank186 lin3xd8_l187.
Local Open Scope nat_scope.
(* lin3xg5_blank187 (written by work/lin3xg5/gen_join.py).  LEVEL 187 FROM THE BLANK TAPE, NO PREMISE: lin3xg5_blank186.onehundredeightysix_closed, then
   lin3xd8_l187.level187_from_entry. *)
Theorem onehundredeightyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 183 181 false (lin3v05_end.Wk 184 181) dst.
Proof.
 destruct lin3xg5_blank186.onehundredeightysix_closed as (src & Start & Nx0).
 destruct (lin3xd8_l187.level187_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
