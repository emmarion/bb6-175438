From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj9_blank211 lin3xj2_l213 lin3xi6_l212.
Local Open Scope nat_scope.
(* lin3xj9_blank213 (written by work/lin3xj9/gen_join.py).  LEVEL 213 FROM THE BLANK TAPE, NO PREMISE: lin3xj9_blank211.twohundredeleven_closed, then
   lin3xi6_l212.level212_from_entry, then lin3xj2_l213.line213_from_entry. *)
Theorem twohundredthirteen_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 209 207 false (lin3v05_end.Wk 210 207) dst.
Proof.
 destruct lin3xj9_blank211.twohundredeleven_closed as (src & Start & Nx0).
 destruct (lin3xi6_l212.level212_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xj2_l213.line213_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
