From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg9_blank193 lin3xd8_l194.
Local Open Scope nat_scope.
(* lin3xg9_blank194 (written by work/lin3xg9/gen_join.py).  LEVEL 194 FROM THE BLANK TAPE, NO PREMISE: lin3xg9_blank193.onehundredninetythree_closed, then
   lin3xd8_l194.level194_from_entry. *)
Theorem onehundredninetyfour_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 190 188 false (lin3v05_end.Wk 191 188) dst.
Proof.
 destruct lin3xg9_blank193.onehundredninetythree_closed as (src & Start & Nx0).
 destruct (lin3xd8_l194.level194_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
