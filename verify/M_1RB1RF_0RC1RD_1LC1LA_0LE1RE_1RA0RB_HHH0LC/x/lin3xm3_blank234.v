From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xm3_blank233 lin3xl3_l234.
Local Open Scope nat_scope.
(* lin3xm3_blank234 (written by work/lin3xm3/gen_join.py).  LEVEL 234 FROM THE BLANK TAPE, NO PREMISE: lin3xm3_blank233.twohundredthirtythree_closed, then
   lin3xl3_l234.level234_from_entry. *)
Theorem twohundredthirtyfour_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 230 228 false (lin3v05_end.Wk 231 228) dst.
Proof.
 destruct lin3xm3_blank233.twohundredthirtythree_closed as (src & Start & Nx0).
 destruct (lin3xl3_l234.level234_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
