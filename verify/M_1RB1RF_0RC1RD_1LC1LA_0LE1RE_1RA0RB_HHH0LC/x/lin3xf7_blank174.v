From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf7_blank173 lin3xa6_l174.
Local Open Scope nat_scope.
(* lin3xf7_blank174 (written by work/lin3xf7/gen_join.py).  LEVEL 174 FROM THE BLANK TAPE, NO PREMISE: lin3xf7_blank173.onehundredseventythree_closed, then
   lin3xa6_l174.onehundredseventyfour_from_entry. *)
Theorem onehundredseventyfour_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 170 168 false (lin3v05_end.Wk 171 168) dst.
Proof.
 destruct lin3xf7_blank173.onehundredseventythree_closed as (src & Start & Nx0).
 destruct (lin3xa6_l174.onehundredseventyfour_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
