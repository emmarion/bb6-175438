From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj0_blank201 lin3xh6_l202.
Local Open Scope nat_scope.
(* lin3xj0_blank202 (written by work/lin3xj0/gen_join.py).  LEVEL 202 FROM THE BLANK TAPE, NO PREMISE: lin3xj0_blank201.twohundredone_closed, then
   lin3xh6_l202.level202_from_entry. *)
Theorem twohundredtwo_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 198 196 false (lin3v05_end.Wk 199 196) dst.
Proof.
 destruct lin3xj0_blank201.twohundredone_closed as (src & Start & Nx0).
 destruct (lin3xh6_l202.level202_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
