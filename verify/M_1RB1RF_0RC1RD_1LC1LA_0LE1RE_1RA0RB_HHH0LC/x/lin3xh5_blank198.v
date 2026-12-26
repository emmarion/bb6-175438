From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xh5_blank197 lin3xe9_l198.
Local Open Scope nat_scope.
(* lin3xh5_blank198 (written by work/lin3xh5/gen_join.py).  LEVEL 198 FROM THE BLANK TAPE, NO PREMISE: lin3xh5_blank197.onehundredninetyseven_closed, then
   lin3xe9_l198.onehundredninetyeight_from_entry. *)
Theorem onehundredninetyeight_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 194 192 false (lin3v05_end.Wk 195 192) dst.
Proof.
 destruct lin3xh5_blank197.onehundredninetyseven_closed as (src & Start & Nx0).
 destruct (lin3xe9_l198.onehundredninetyeight_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
