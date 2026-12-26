From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xm3_blank237 lin3xl8_l238.
Local Open Scope nat_scope.
(* lin3xm3_blank238 (written by work/lin3xm3/gen_join.py).  LEVEL 238 FROM THE BLANK TAPE, NO PREMISE: lin3xm3_blank237.twohundredthirtyseven_closed, then
   lin3xl8_l238.level238_from_entry. *)
Theorem twohundredthirtyeight_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 234 232 false (lin3v05_end.Wk 235 232) dst.
Proof.
 destruct lin3xm3_blank237.twohundredthirtyseven_closed as (src & Start & Nx0).
 destruct (lin3xl8_l238.level238_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
