From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg5_blank181 lin3xc3_l182.
Local Open Scope nat_scope.
(* lin3xg5_blank182 (written by work/lin3xg5/gen_join.py).  LEVEL 182 FROM THE BLANK TAPE, NO PREMISE: lin3xg5_blank181.onehundredeightyone_closed, then
   lin3xc3_l182.onehundredeightytwo_from_entry. *)
Theorem onehundredeightytwo_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 178 176 false (lin3v05_end.Wk 179 176) dst.
Proof.
 destruct lin3xg5_blank181.onehundredeightyone_closed as (src & Start & Nx0).
 destruct (lin3xc3_l182.onehundredeightytwo_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
