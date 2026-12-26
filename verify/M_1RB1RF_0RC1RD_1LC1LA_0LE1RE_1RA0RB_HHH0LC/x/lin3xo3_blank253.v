From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xn6_blank251 lin3exeb_line253 lin3xn2_l252.
Local Open Scope nat_scope.
(* lin3xo3_blank253 (written by work/lin3xo3/gen_join.py).  LEVEL 253 FROM THE BLANK TAPE, NO PREMISE: lin3xn6_blank251.twohundredfiftyone_closed, then
   lin3xn2_l252.level252_from_entry, then lin3exeb_line253.line253_from_entry. *)
Theorem twohundredfiftythree_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 249 247 false (lin3v05_end.Wk 250 247) dst.
Proof.
 destruct lin3xn6_blank251.twohundredfiftyone_closed as (src & Start & Nx0).
 destruct (lin3xn2_l252.level252_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3exeb_line253.line253_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
