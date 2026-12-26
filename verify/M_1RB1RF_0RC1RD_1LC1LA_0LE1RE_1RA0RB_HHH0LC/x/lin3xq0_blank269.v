From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xq0_blank267 lin3xp5_l269 lin3xp4_l268.
Local Open Scope nat_scope.
(* lin3xq0_blank269 (written by work/lin3xq0/gen_join.py).  LEVEL 269 FROM THE BLANK TAPE, NO PREMISE: lin3xq0_blank267.twohundredsixtyseven_closed, then
   lin3xp4_l268.level268_from_entry, then lin3xp5_l269.line269_from_entry. *)
Theorem twohundredsixtynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 265 263 false (lin3v05_end.Wk 266 263) dst.
Proof.
 destruct lin3xq0_blank267.twohundredsixtyseven_closed as (src & Start & Nx0).
 destruct (lin3xp4_l268.level268_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xp5_l269.line269_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
