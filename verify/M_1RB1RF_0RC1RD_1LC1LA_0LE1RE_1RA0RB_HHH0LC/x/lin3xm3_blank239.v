From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xm3_blank238 lin3xh1_l239.
Local Open Scope nat_scope.
(* lin3xm3_blank239 (written by work/lin3xm3/gen_join.py).  LEVEL 239 FROM THE BLANK TAPE, NO PREMISE: lin3xm3_blank238.twohundredthirtyeight_closed, then
   lin3xh1_l239.level239_from_entry. *)
Theorem twohundredthirtynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 235 233 false (lin3v05_end.Wk 236 233) dst.
Proof.
 destruct lin3xm3_blank238.twohundredthirtyeight_closed as (src & Start & Nx0).
 destruct (lin3xh1_l239.level239_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
