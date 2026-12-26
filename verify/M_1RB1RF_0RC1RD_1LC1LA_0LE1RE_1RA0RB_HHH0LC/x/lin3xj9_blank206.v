From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj0_blank205 lin3xi9_l206.
Local Open Scope nat_scope.
(* lin3xj9_blank206 (written by work/lin3xj9/gen_join.py).  LEVEL 206 FROM THE BLANK TAPE, NO PREMISE: lin3xj0_blank205.twohundredfive_closed, then
   lin3xi9_l206.level206_from_entry. *)
Theorem twohundredsix_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 202 200 false (lin3v05_end.Wk 203 200) dst.
Proof.
 destruct lin3xj0_blank205.twohundredfive_closed as (src & Start & Nx0).
 destruct (lin3xi9_l206.level206_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
