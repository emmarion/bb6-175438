From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xh5_blank199 lin3xh4_l201 lin3xd8_l200.
Local Open Scope nat_scope.
(* lin3xj0_blank201 (written by work/lin3xj0/gen_join.py).  LEVEL 201 FROM THE BLANK TAPE, NO PREMISE: lin3xh5_blank199.onehundredninetynine_closed, then
   lin3xd8_l200.level200_from_entry, then lin3xh4_l201.line201_from_entry. *)
Theorem twohundredone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 197 195 false (lin3v05_end.Wk 198 195) dst.
Proof.
 destruct lin3xh5_blank199.onehundredninetynine_closed as (src & Start & Nx0).
 destruct (lin3xd8_l200.level200_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xh4_l201.line201_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
