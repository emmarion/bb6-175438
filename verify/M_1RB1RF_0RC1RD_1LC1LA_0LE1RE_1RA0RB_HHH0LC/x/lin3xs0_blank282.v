From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xr9_blank281 lin3xr4_l282.
Local Open Scope nat_scope.
(* lin3xs0_blank282 (written by work/lin3xs0/gen_join.py).  LEVEL 282 FROM THE BLANK TAPE, NO PREMISE: lin3xr9_blank281.twohundredeightyone_closed, then
   lin3xr4_l282.level282_from_entry. *)
Theorem twohundredeightytwo_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 278 276 false (lin3v05_end.Wk 279 276) dst.
Proof.
 destruct lin3xr9_blank281.twohundredeightyone_closed as (src & Start & Nx0).
 destruct (lin3xr4_l282.level282_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
