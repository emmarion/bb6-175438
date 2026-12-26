From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj9_blank219 lin3xk6_l221 lin3xk0_l220.
Local Open Scope nat_scope.
(* lin3xl6_blank221 (written by work/lin3xl6/gen_join.py).  LEVEL 221 FROM THE BLANK TAPE, NO PREMISE: lin3xj9_blank219.twohundrednineteen_closed, then
   lin3xk0_l220.level220_from_entry, then lin3xk6_l221.line221_from_entry. *)
Theorem twohundredtwentyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 217 215 false (lin3v05_end.Wk 218 215) dst.
Proof.
 destruct lin3xj9_blank219.twohundrednineteen_closed as (src & Start & Nx0).
 destruct (lin3xk0_l220.level220_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xk6_l221.line221_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
