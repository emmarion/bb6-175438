From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank157 lin3xa1_l158.
Local Open Scope nat_scope.
(* lin3xf0_blank158 (written by work/lin3xf0/gen_join.py).  LEVEL 158 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank157.onehundredfiftyseven_closed, then
   lin3xa1_l158.onehundredfiftyeight_from_entry. *)
Theorem onehundredfiftyeight_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 154 152 false (lin3v05_end.Wk 155 152) dst.
Proof.
 destruct lin3xf0_blank157.onehundredfiftyseven_closed as (src & Start & Nx0).
 destruct (lin3xa1_l158.onehundredfiftyeight_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
