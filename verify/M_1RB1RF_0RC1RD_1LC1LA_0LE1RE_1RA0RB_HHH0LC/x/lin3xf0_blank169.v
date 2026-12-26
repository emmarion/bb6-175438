From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank167 lin3ex6u_line169 lin3xa7_onehundredsixtyeight.
Local Open Scope nat_scope.
(* lin3xf0_blank169 (written by work/lin3xf0/gen_join.py).  LEVEL 169 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank167.onehundredsixtyseven_closed, then
   lin3xa7_onehundredsixtyeight.onehundredsixtyeight_line, then lin3ex6u_line169.line169_from_entry. *)
Theorem onehundredsixtynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 165 163 false (lin3v05_end.Wk 166 163) dst.
Proof.
 destruct lin3xf0_blank167.onehundredsixtyseven_closed as (src & Start & Nx0).
 destruct (lin3xa7_onehundredsixtyeight.onehundredsixtyeight_line src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3ex6u_line169.line169_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
