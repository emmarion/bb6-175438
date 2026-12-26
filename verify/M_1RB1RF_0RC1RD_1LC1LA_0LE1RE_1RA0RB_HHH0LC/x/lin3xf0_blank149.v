From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xd1_blank147 lin3xe5_l149 lin3xe3_l148.
Local Open Scope nat_scope.
(* lin3xf0_blank149 (written by work/lin3xf0/gen_join.py).  LEVEL 149 FROM THE BLANK TAPE, NO PREMISE: lin3xd1_blank147.onehundredfortyseven_closed, then
   lin3xe3_l148.onehundredfortyeight_from_entry, then lin3xe5_l149.line149_from_entry. *)
Theorem onehundredfortynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 145 143 false (lin3v05_end.Wk 146 143) dst.
Proof.
 destruct lin3xd1_blank147.onehundredfortyseven_closed as (src & Start & Nx0).
 destruct (lin3xe3_l148.onehundredfortyeight_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xe5_l149.line149_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
