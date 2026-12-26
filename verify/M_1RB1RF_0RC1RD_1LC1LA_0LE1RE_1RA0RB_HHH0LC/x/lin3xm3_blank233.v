From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xl6_blank231 lin3xl2_l233 lin3xl1_l232.
Local Open Scope nat_scope.
(* lin3xm3_blank233 (written by work/lin3xm3/gen_join.py).  LEVEL 233 FROM THE BLANK TAPE, NO PREMISE: lin3xl6_blank231.twohundredthirtyone_closed, then
   lin3xl1_l232.level232_from_entry, then lin3xl2_l233.line233_from_entry. *)
Theorem twohundredthirtythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 229 227 false (lin3v05_end.Wk 230 227) dst.
Proof.
 destruct lin3xl6_blank231.twohundredthirtyone_closed as (src & Start & Nx0).
 destruct (lin3xl1_l232.level232_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xl2_l233.line233_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
