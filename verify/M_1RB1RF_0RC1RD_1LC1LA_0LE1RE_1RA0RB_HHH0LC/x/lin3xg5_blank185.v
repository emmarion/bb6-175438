From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg5_blank183 lin3xe8_l185 lin3xc4_onehundredeightyfour.
Local Open Scope nat_scope.
(* lin3xg5_blank185 (written by work/lin3xg5/gen_join.py).  LEVEL 185 FROM THE BLANK TAPE, NO PREMISE: lin3xg5_blank183.onehundredeightythree_closed, then
   lin3xc4_onehundredeightyfour.onehundredeightyfour_line, then lin3xe8_l185.line185_from_entry. *)
Theorem onehundredeightyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 181 179 false (lin3v05_end.Wk 182 179) dst.
Proof.
 destruct lin3xg5_blank183.onehundredeightythree_closed as (src & Start & Nx0).
 destruct (lin3xc4_onehundredeightyfour.onehundredeightyfour_line src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xe8_l185.line185_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
