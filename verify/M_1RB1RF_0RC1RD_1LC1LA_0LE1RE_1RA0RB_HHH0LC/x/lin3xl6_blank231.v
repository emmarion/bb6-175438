From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xl6_blank230 lin3xl0_l231.
Local Open Scope nat_scope.
(* lin3xl6_blank231 (written by work/lin3xl6/gen_join.py).  LEVEL 231 FROM THE BLANK TAPE, NO PREMISE: lin3xl6_blank230.twohundredthirty_closed, then
   lin3xl0_l231.level231_from_entry. *)
Theorem twohundredthirtyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 227 225 false (lin3v05_end.Wk 228 225) dst.
Proof.
 destruct lin3xl6_blank230.twohundredthirty_closed as (src & Start & Nx0).
 destruct (lin3xl0_l231.level231_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
