From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf7_blank171 lin3xe1_l173 lin3xc1_onehundredseventytwo.
Local Open Scope nat_scope.
(* lin3xf7_blank173 (written by work/lin3xf7/gen_join.py).  LEVEL 173 FROM THE BLANK TAPE, NO PREMISE: lin3xf7_blank171.onehundredseventyone_closed, then
   lin3xc1_onehundredseventytwo.onehundredseventytwo_line, then lin3xe1_l173.line173_from_entry. *)
Theorem onehundredseventythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 169 167 false (lin3v05_end.Wk 170 167) dst.
Proof.
 destruct lin3xf7_blank171.onehundredseventyone_closed as (src & Start & Nx0).
 destruct (lin3xc1_onehundredseventytwo.onehundredseventytwo_line src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xe1_l173.line173_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
