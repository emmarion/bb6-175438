From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xl6_blank222 lin3xj7_l223.
Local Open Scope nat_scope.
(* lin3xl6_blank223 (written by work/lin3xl6/gen_join.py).  LEVEL 223 FROM THE BLANK TAPE, NO PREMISE: lin3xl6_blank222.twohundredtwentytwo_closed, then
   lin3xj7_l223.level223_from_entry. *)
Theorem twohundredtwentythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 219 217 false (lin3v05_end.Wk 220 217) dst.
Proof.
 destruct lin3xl6_blank222.twohundredtwentytwo_closed as (src & Start & Nx0).
 destruct (lin3xj7_l223.level223_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
