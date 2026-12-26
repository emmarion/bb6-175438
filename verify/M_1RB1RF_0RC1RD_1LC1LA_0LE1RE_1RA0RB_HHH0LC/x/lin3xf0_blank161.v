From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank159 lin3xc8_l161 lin3xa3_onehundredsixty.
Local Open Scope nat_scope.
(* lin3xf0_blank161 (written by work/lin3xf0/gen_join.py).  LEVEL 161 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank159.onehundredfiftynine_closed, then
   lin3xa3_onehundredsixty.onehundredsixty_line, then lin3xc8_l161.onehundredsixtyone_from_entry. *)
Theorem onehundredsixtyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 157 155 false (lin3v05_end.Wk 158 155) dst.
Proof.
 destruct lin3xf0_blank159.onehundredfiftynine_closed as (src & Start & Nx0).
 destruct (lin3xa3_onehundredsixty.onehundredsixty_line src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xc8_l161.onehundredsixtyone_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
