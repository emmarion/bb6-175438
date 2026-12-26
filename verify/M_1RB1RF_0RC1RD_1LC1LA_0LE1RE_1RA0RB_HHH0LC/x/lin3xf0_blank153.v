From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank151 lin3xb4_l153 lin3xb2_onehundredfiftytwo.
Local Open Scope nat_scope.
(* lin3xf0_blank153 (written by work/lin3xf0/gen_join.py).  LEVEL 153 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank151.onehundredfiftyone_closed, then
   lin3xb2_onehundredfiftytwo.onehundredfiftytwo_line, then lin3xb4_l153.onehundredfiftythree_from_entry. *)
Theorem onehundredfiftythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 149 147 false (lin3v05_end.Wk 150 147) dst.
Proof.
 destruct lin3xf0_blank151.onehundredfiftyone_closed as (src & Start & Nx0).
 destruct (lin3xb2_onehundredfiftytwo.onehundredfiftytwo_line src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xb4_l153.onehundredfiftythree_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
