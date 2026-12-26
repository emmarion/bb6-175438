From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj0_blank202 lin3xh7_l203.
Local Open Scope nat_scope.
(* lin3xj0_blank203 (written by work/lin3xj0/gen_join.py).  LEVEL 203 FROM THE BLANK TAPE, NO PREMISE: lin3xj0_blank202.twohundredtwo_closed, then
   lin3xh7_l203.level203_from_entry. *)
Theorem twohundredthree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 199 197 false (lin3v05_end.Wk 200 197) dst.
Proof.
 destruct lin3xj0_blank202.twohundredtwo_closed as (src & Start & Nx0).
 destruct (lin3xh7_l203.level203_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
