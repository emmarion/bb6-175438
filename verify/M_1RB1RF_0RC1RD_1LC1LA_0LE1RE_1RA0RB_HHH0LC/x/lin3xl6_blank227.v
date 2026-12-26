From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xl6_blank226 lin3xk7_l227.
Local Open Scope nat_scope.
(* lin3xl6_blank227 (written by work/lin3xl6/gen_join.py).  LEVEL 227 FROM THE BLANK TAPE, NO PREMISE: lin3xl6_blank226.twohundredtwentysix_closed, then
   lin3xk7_l227.level227_from_entry. *)
Theorem twohundredtwentyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 223 221 false (lin3v05_end.Wk 224 221) dst.
Proof.
 destruct lin3xl6_blank226.twohundredtwentysix_closed as (src & Start & Nx0).
 destruct (lin3xk7_l227.level227_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
