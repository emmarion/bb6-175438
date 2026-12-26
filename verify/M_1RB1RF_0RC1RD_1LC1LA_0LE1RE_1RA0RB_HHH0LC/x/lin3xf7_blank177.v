From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf7_blank175 lin3xd5_l177 lin3xc2_onehundredseventysix.
Local Open Scope nat_scope.
(* lin3xf7_blank177 (written by work/lin3xf7/gen_join.py).  LEVEL 177 FROM THE BLANK TAPE, NO PREMISE: lin3xf7_blank175.onehundredseventyfive_closed, then
   lin3xc2_onehundredseventysix.onehundredseventysix_line, then lin3xd5_l177.line177_from_entry. *)
Theorem onehundredseventyseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 173 171 false (lin3v05_end.Wk 174 171) dst.
Proof.
 destruct lin3xf7_blank175.onehundredseventyfive_closed as (src & Start & Nx0).
 destruct (lin3xc2_onehundredseventysix.onehundredseventysix_line src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xd5_l177.line177_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
