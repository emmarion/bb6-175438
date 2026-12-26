From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xf7_blank174 lin3xa8_l175.
Local Open Scope nat_scope.
(* lin3xf7_blank175 (written by work/lin3xf7/gen_join.py).  LEVEL 175 FROM THE BLANK TAPE, NO PREMISE: lin3xf7_blank174.onehundredseventyfour_closed, then
   lin3xa8_l175.onehundredseventyfive_from_entry. *)
Theorem onehundredseventyfive_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 171 169 false (lin3v05_end.Wk 172 169) dst.
Proof.
 destruct lin3xf7_blank174.onehundredseventyfour_closed as (src & Start & Nx0).
 destruct (lin3xa8_l175.onehundredseventyfive_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
