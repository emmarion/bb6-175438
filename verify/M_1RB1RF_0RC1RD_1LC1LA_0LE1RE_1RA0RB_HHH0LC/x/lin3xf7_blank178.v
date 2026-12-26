From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf7_blank177 lin3xb5_l178.
Local Open Scope nat_scope.
(* lin3xf7_blank178 (written by work/lin3xf7/gen_join.py).  LEVEL 178 FROM THE BLANK TAPE, NO PREMISE: lin3xf7_blank177.onehundredseventyseven_closed, then
   lin3xb5_l178.onehundredseventyeight_from_entry. *)
Theorem onehundredseventyeight_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 174 172 false (lin3v05_end.Wk 175 172) dst.
Proof.
 destruct lin3xf7_blank177.onehundredseventyseven_closed as (src & Start & Nx0).
 destruct (lin3xb5_l178.onehundredseventyeight_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
