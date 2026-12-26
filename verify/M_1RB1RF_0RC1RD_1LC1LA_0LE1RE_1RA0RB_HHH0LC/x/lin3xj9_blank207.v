From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj9_blank206 lin3xe2_l207.
Local Open Scope nat_scope.
(* lin3xj9_blank207 (written by work/lin3xj9/gen_join.py).  LEVEL 207 FROM THE BLANK TAPE, NO PREMISE: lin3xj9_blank206.twohundredsix_closed, then
   lin3xe2_l207.twohundredseven_from_entry. *)
Theorem twohundredseven_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 203 201 false (lin3v05_end.Wk 204 201) dst.
Proof.
 destruct lin3xj9_blank206.twohundredsix_closed as (src & Start & Nx0).
 destruct (lin3xe2_l207.twohundredseven_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
