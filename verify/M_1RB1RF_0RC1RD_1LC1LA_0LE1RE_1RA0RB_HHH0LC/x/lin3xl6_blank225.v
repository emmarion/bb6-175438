From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xl6_blank223 lin3xk4_l225 lin3xj8_l224.
Local Open Scope nat_scope.
(* lin3xl6_blank225 (written by work/lin3xl6/gen_join.py).  LEVEL 225 FROM THE BLANK TAPE, NO PREMISE: lin3xl6_blank223.twohundredtwentythree_closed, then
   lin3xj8_l224.level224_from_entry, then lin3xk4_l225.line225_from_entry. *)
Theorem twohundredtwentyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 221 219 false (lin3v05_end.Wk 222 219) dst.
Proof.
 destruct lin3xl6_blank223.twohundredtwentythree_closed as (src & Start & Nx0).
 destruct (lin3xj8_l224.level224_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xk4_l225.line225_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
