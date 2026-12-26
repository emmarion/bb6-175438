From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank154 lin3x99_l155.
Local Open Scope nat_scope.
(* lin3xf0_blank155 (written by work/lin3xf0/gen_join.py).  LEVEL 155 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank154.onehundredfiftyfour_closed, then
   lin3x99_l155.onehundredfiftyfive_from_entry. *)
Theorem onehundredfiftyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 151 149 false (lin3v05_end.Wk 152 149) dst.
Proof.
 destruct lin3xf0_blank154.onehundredfiftyfour_closed as (src & Start & Nx0).
 destruct (lin3x99_l155.onehundredfiftyfive_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
