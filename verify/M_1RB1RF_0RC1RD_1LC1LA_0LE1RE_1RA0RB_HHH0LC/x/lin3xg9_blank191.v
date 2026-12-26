From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xg9_blank190 lin3xd8_l191.
Local Open Scope nat_scope.
(* lin3xg9_blank191 (written by work/lin3xg9/gen_join.py).  LEVEL 191 FROM THE BLANK TAPE, NO PREMISE: lin3xg9_blank190.onehundredninety_closed, then
   lin3xd8_l191.level191_from_entry. *)
Theorem onehundredninetyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 187 185 false (lin3v05_end.Wk 188 185) dst.
Proof.
 destruct lin3xg9_blank190.onehundredninety_closed as (src & Start & Nx0).
 destruct (lin3xd8_l191.level191_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
