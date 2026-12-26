From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank158 lin3xa2_l159.
Local Open Scope nat_scope.
(* lin3xf0_blank159 (written by work/lin3xf0/gen_join.py).  LEVEL 159 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank158.onehundredfiftyeight_closed, then
   lin3xa2_l159.onehundredfiftynine_from_entry. *)
Theorem onehundredfiftynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 155 153 false (lin3v05_end.Wk 156 153) dst.
Proof.
 destruct lin3xf0_blank158.onehundredfiftyeight_closed as (src & Start & Nx0).
 destruct (lin3xa2_l159.onehundredfiftynine_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
