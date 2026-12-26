From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank155 lin3xa0_onehundredfiftyseven lin3xb3_onehundredfiftysix.
Local Open Scope nat_scope.
(* lin3xf0_blank157 (written by work/lin3xf0/gen_join.py).  LEVEL 157 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank155.onehundredfiftyfive_closed, then
   lin3xb3_onehundredfiftysix.onehundredfiftysix_line, then lin3xa0_onehundredfiftyseven.onehundredfiftyseven_from_entry. *)
Theorem onehundredfiftyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 153 151 false (lin3v05_end.Wk 154 151) dst.
Proof.
 destruct lin3xf0_blank155.onehundredfiftyfive_closed as (src & Start & Nx0).
 destruct (lin3xb3_onehundredfiftysix.onehundredfiftysix_line src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xa0_onehundredfiftyseven.onehundredfiftyseven_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
