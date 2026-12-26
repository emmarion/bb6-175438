From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank150 lin3xe0_l151.
Local Open Scope nat_scope.
(* lin3xf0_blank151 (written by work/lin3xf0/gen_join.py).  LEVEL 151 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank150.onehundredfifty_closed, then
   lin3xe0_l151.onehundredfiftyone_from_entry. *)
Theorem onehundredfiftyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 147 145 false (lin3v05_end.Wk 148 145) dst.
Proof.
 destruct lin3xf0_blank150.onehundredfifty_closed as (src & Start & Nx0).
 destruct (lin3xe0_l151.onehundredfiftyone_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
