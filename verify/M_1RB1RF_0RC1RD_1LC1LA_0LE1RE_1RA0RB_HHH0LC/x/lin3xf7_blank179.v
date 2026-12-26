From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf7_blank178 lin3xb6_l179.
Local Open Scope nat_scope.
(* lin3xf7_blank179 (written by work/lin3xf7/gen_join.py).  LEVEL 179 FROM THE BLANK TAPE, NO PREMISE: lin3xf7_blank178.onehundredseventyeight_closed, then
   lin3xb6_l179.onehundredseventynine_from_entry. *)
Theorem onehundredseventynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 175 173 false (lin3v05_end.Wk 176 173) dst.
Proof.
 destruct lin3xf7_blank178.onehundredseventyeight_closed as (src & Start & Nx0).
 destruct (lin3xb6_l179.onehundredseventynine_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
