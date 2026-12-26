From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank169 lin3xa5_l170.
Local Open Scope nat_scope.
(* lin3xf0_blank170 (written by work/lin3xf0/gen_join.py).  LEVEL 170 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank169.onehundredsixtynine_closed, then
   lin3xa5_l170.onehundredseventy_from_entry. *)
Theorem onehundredseventy_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 166 164 false (lin3v05_end.Wk 167 164) dst.
Proof.
 destruct lin3xf0_blank169.onehundredsixtynine_closed as (src & Start & Nx0).
 destruct (lin3xa5_l170.onehundredseventy_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
