From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank170 lin3xd9_l171.
Local Open Scope nat_scope.
(* lin3xf7_blank171 (written by work/lin3xf7/gen_join.py).  LEVEL 171 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank170.onehundredseventy_closed, then
   lin3xd9_l171.onehundredseventyone_from_entry. *)
Theorem onehundredseventyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 167 165 false (lin3v05_end.Wk 168 165) dst.
Proof.
 destruct lin3xf0_blank170.onehundredseventy_closed as (src & Start & Nx0).
 destruct (lin3xd9_l171.onehundredseventyone_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
