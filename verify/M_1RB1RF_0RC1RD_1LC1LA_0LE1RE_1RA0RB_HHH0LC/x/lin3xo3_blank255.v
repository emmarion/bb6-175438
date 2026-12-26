From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xo3_blank254 lin3xn4_l255.
Local Open Scope nat_scope.
(* lin3xo3_blank255 (written by work/lin3xo3/gen_join.py).  LEVEL 255 FROM THE BLANK TAPE, NO PREMISE: lin3xo3_blank254.twohundredfiftyfour_closed, then
   lin3xn4_l255.level255_from_entry. *)
Theorem twohundredfiftyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 251 249 false (lin3v05_end.Wk 252 249) dst.
Proof.
 destruct lin3xo3_blank254.twohundredfiftyfour_closed as (src & Start & Nx0).
 destruct (lin3xn4_l255.level255_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
