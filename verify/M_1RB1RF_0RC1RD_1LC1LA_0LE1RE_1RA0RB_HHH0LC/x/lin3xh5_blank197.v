From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg9_blank195 lin3xg3_l197 lin3xf5_l196.
Local Open Scope nat_scope.
(* lin3xh5_blank197 (written by work/lin3xh5/gen_join.py).  LEVEL 197 FROM THE BLANK TAPE, NO PREMISE: lin3xg9_blank195.onehundredninetyfive_closed, then
   lin3xf5_l196.onehundredninetysix_from_entry, then lin3xg3_l197.line197_from_entry. *)
Theorem onehundredninetyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 193 191 false (lin3v05_end.Wk 194 191) dst.
Proof.
 destruct lin3xg9_blank195.onehundredninetyfive_closed as (src & Start & Nx0).
 destruct (lin3xf5_l196.onehundredninetysix_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xg3_l197.line197_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
