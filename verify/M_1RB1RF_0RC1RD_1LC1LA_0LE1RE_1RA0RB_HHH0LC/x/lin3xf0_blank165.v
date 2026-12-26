From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank163 lin3xd3_l165 lin3xa4_onehundredsixtyfour.
Local Open Scope nat_scope.
(* lin3xf0_blank165 (written by work/lin3xf0/gen_join.py).  LEVEL 165 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank163.onehundredsixtythree_closed, then
   lin3xa4_onehundredsixtyfour.onehundredsixtyfour_line, then lin3xd3_l165.onehundredsixtyfive_from_entry. *)
Theorem onehundredsixtyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 161 159 false (lin3v05_end.Wk 162 159) dst.
Proof.
 destruct lin3xf0_blank163.onehundredsixtythree_closed as (src & Start & Nx0).
 destruct (lin3xa4_onehundredsixtyfour.onehundredsixtyfour_line src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xd3_l165.onehundredsixtyfive_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
