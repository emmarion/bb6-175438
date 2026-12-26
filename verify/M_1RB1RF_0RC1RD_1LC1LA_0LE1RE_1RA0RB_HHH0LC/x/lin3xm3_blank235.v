From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xm3_blank234 lin3xl4_l235.
Local Open Scope nat_scope.
(* lin3xm3_blank235 (written by work/lin3xm3/gen_join.py).  LEVEL 235 FROM THE BLANK TAPE, NO PREMISE: lin3xm3_blank234.twohundredthirtyfour_closed, then
   lin3xl4_l235.level235_from_entry. *)
Theorem twohundredthirtyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 231 229 false (lin3v05_end.Wk 232 229) dst.
Proof.
 destruct lin3xm3_blank234.twohundredthirtyfour_closed as (src & Start & Nx0).
 destruct (lin3xl4_l235.level235_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
