From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf0_blank166 lin3xc0_l167.
Local Open Scope nat_scope.
(* lin3xf0_blank167 (written by work/lin3xf0/gen_join.py).  LEVEL 167 FROM THE BLANK TAPE, NO PREMISE: lin3xf0_blank166.onehundredsixtysix_closed, then
   lin3xc0_l167.onehundredsixtyseven_from_entry. *)
Theorem onehundredsixtyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 163 161 false (lin3v05_end.Wk 164 161) dst.
Proof.
 destruct lin3xf0_blank166.onehundredsixtysix_closed as (src & Start & Nx0).
 destruct (lin3xc0_l167.onehundredsixtyseven_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
