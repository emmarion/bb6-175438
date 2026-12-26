From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank149 lin3x96_l150.
Local Open Scope nat_scope.
(* lin3xf0_blank150 (written by work/lin3xf0/gen_join.py).  LEVEL 150 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank149.onehundredfortynine_closed, then
   lin3x96_l150.onehundredfifty_from_entry. *)
Theorem onehundredfifty_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 146 144 false (lin3v05_end.Wk 147 144) dst.
Proof.
 destruct lin3xf0_blank149.onehundredfortynine_closed as (src & Start & Nx0).
 destruct (lin3x96_l150.onehundredfifty_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
