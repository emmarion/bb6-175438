From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj9_blank207 lin3xi3_l209 lin3xi4_l208.
Local Open Scope nat_scope.
(* lin3xj9_blank209 (written by work/lin3xj9/gen_join.py).  LEVEL 209 FROM THE BLANK TAPE, NO PREMISE: lin3xj9_blank207.twohundredseven_closed, then
   lin3xi4_l208.level208_from_entry, then lin3xi3_l209.line209_from_entry. *)
Theorem twohundrednine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 205 203 false (lin3v05_end.Wk 206 203) dst.
Proof.
 destruct lin3xj9_blank207.twohundredseven_closed as (src & Start & Nx0).
 destruct (lin3xi4_l208.level208_from_entry src Start Nx0) as (d0 & Run0 & En).
 destruct (lin3xi3_l209.line209_from_entry src d0 Start Run0 En) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
