From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xm3_blank235 lin3xl7_l237 lin3xl5_l236.
Local Open Scope nat_scope.
(* lin3xm3_blank237 (written by work/lin3xm3/gen_join.py).  LEVEL 237 FROM THE BLANK TAPE, NO PREMISE: lin3xm3_blank235.twohundredthirtyfive_closed, then
   lin3xl5_l236.level236_from_entry, then lin3xl7_l237.line237_from_entry. *)
Theorem twohundredthirtyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 233 231 false (lin3v05_end.Wk 234 231) dst.
Proof.
 destruct lin3xm3_blank235.twohundredthirtyfive_closed as (src & Start & Nx0).
 destruct (lin3xl5_l236.level236_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xl7_l237.line237_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
