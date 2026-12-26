From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank153 lin3x97_l154.
Local Open Scope nat_scope.
(* lin3xf0_blank154 (written by work/lin3xf0/gen_join.py).  LEVEL 154 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank153.onehundredfiftythree_closed, then
   lin3x97_l154.onehundredfiftyfour_from_entry. *)
Theorem onehundredfiftyfour_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 150 148 false (lin3v05_end.Wk 151 148) dst.
Proof.
 destruct lin3xf0_blank153.onehundredfiftythree_closed as (src & Start & Nx0).
 destruct (lin3x97_l154.onehundredfiftyfour_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
