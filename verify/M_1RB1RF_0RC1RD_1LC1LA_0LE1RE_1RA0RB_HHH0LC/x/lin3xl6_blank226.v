From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xl6_blank225 lin3xi2_l226.
Local Open Scope nat_scope.
(* lin3xl6_blank226 (written by work/lin3xl6/gen_join.py).  LEVEL 226 FROM THE BLANK TAPE, NO PREMISE: lin3xl6_blank225.twohundredtwentyfive_closed, then
   lin3xi2_l226.twohundredtwentysix_from_entry. *)
Theorem twohundredtwentysix_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 222 220 false (lin3v05_end.Wk 223 220) dst.
Proof.
 destruct lin3xl6_blank225.twohundredtwentyfive_closed as (src & Start & Nx0).
 destruct (lin3xi2_l226.twohundredtwentysix_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
