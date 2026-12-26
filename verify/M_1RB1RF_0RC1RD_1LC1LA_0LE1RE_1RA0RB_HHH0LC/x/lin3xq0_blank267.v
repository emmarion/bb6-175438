From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xq0_blank266 lin3xp3_l267.
Local Open Scope nat_scope.
(* lin3xq0_blank267 (written by work/lin3xq0/gen_join.py).  LEVEL 267 FROM THE BLANK TAPE, NO PREMISE: lin3xq0_blank266.twohundredsixtysix_closed, then
   lin3xp3_l267.level267_from_entry. *)
Theorem twohundredsixtyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 263 261 false (lin3v05_end.Wk 264 261) dst.
Proof.
 destruct lin3xq0_blank266.twohundredsixtysix_closed as (src & Start & Nx0).
 destruct (lin3xp3_l267.level267_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
