From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xn6_blank250 lin3xn1_l251.
Local Open Scope nat_scope.
(* lin3xn6_blank251 (written by work/lin3xn6/gen_join.py).  LEVEL 251 FROM THE BLANK TAPE, NO PREMISE: lin3xn6_blank250.twohundredfifty_closed, then
   lin3xn1_l251.level251_from_entry. *)
Theorem twohundredfiftyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 247 245 false (lin3v05_end.Wk 248 245) dst.
Proof.
 destruct lin3xn6_blank250.twohundredfifty_closed as (src & Start & Nx0).
 destruct (lin3xn1_l251.level251_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
