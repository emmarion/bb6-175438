From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xl6_blank227 lin3xf3_line229 lin3xk8_l228.
Local Open Scope nat_scope.
(* lin3xl6_blank229 (written by work/lin3xl6/gen_join.py).  LEVEL 229 FROM THE BLANK TAPE, NO PREMISE: lin3xl6_blank227.twohundredtwentyseven_closed, then
   lin3xk8_l228.level228_from_entry, then lin3xf3_line229.line229_from_entry. *)
Theorem twohundredtwentynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 225 223 false (lin3v05_end.Wk 226 223) dst.
Proof.
 destruct lin3xl6_blank227.twohundredtwentyseven_closed as (src & Start & Nx0).
 destruct (lin3xk8_l228.level228_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xf3_line229.line229_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
