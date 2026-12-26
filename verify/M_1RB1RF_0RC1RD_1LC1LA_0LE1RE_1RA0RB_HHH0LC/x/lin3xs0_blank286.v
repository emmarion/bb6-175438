From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xs0_blank285 lin3xp1_l286.
Local Open Scope nat_scope.
(* lin3xs0_blank286 (written by work/lin3xs0/gen_join.py).  LEVEL 286 FROM THE BLANK TAPE, NO PREMISE: lin3xs0_blank285.twohundredeightyfive_closed, then
   lin3xp1_l286.level286_from_entry. *)
Theorem twohundredeightysix_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 282 280 false (lin3v05_end.Wk 283 280) dst.
Proof.
 destruct lin3xs0_blank285.twohundredeightyfive_closed as (src & Start & Nx0).
 destruct (lin3xp1_l286.level286_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
