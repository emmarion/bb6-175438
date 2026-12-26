From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xm3_blank239 lin3xm0_l241 lin3xl9_l240.
Local Open Scope nat_scope.
(* lin3xm3_blank241 (written by work/lin3xm3/gen_join.py).  LEVEL 241 FROM THE BLANK TAPE, NO PREMISE: lin3xm3_blank239.twohundredthirtynine_closed, then
   lin3xl9_l240.level240_from_entry, then lin3xm0_l241.line241_from_entry. *)
Theorem twohundredfortyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 237 235 false (lin3v05_end.Wk 238 235) dst.
Proof.
 destruct lin3xm3_blank239.twohundredthirtynine_closed as (src & Start & Nx0).
 destruct (lin3xl9_l240.level240_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xm0_l241.line241_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
