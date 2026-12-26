From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg9_blank194 lin3xd8_l195.
Local Open Scope nat_scope.
(* lin3xg9_blank195 (written by work/lin3xg9/gen_join.py).  LEVEL 195 FROM THE BLANK TAPE, NO PREMISE: lin3xg9_blank194.onehundredninetyfour_closed, then
   lin3xd8_l195.level195_from_entry. *)
Theorem onehundredninetyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 191 189 false (lin3v05_end.Wk 192 189) dst.
Proof.
 destruct lin3xg9_blank194.onehundredninetyfour_closed as (src & Start & Nx0).
 destruct (lin3xd8_l195.level195_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
