From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xh5_blank198 lin3xd8_l199.
Local Open Scope nat_scope.
(* lin3xh5_blank199 (written by work/lin3xh5/gen_join.py).  LEVEL 199 FROM THE BLANK TAPE, NO PREMISE: lin3xh5_blank198.onehundredninetyeight_closed, then
   lin3xd8_l199.level199_from_entry. *)
Theorem onehundredninetynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 195 193 false (lin3v05_end.Wk 196 193) dst.
Proof.
 destruct lin3xh5_blank198.onehundredninetyeight_closed as (src & Start & Nx0).
 destruct (lin3xd8_l199.level199_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
