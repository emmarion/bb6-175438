From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xp6_blank265 lin3xp2_l266.
Local Open Scope nat_scope.
(* lin3xq0_blank266 (written by work/lin3xq0/gen_join.py).  LEVEL 266 FROM THE BLANK TAPE, NO PREMISE: lin3xp6_blank265.twohundredsixtyfive_closed, then
   lin3xp2_l266.level266_from_entry. *)
Theorem twohundredsixtysix_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 262 260 false (lin3v05_end.Wk 263 260) dst.
Proof.
 destruct lin3xp6_blank265.twohundredsixtyfive_closed as (src & Start & Nx0).
 destruct (lin3xp2_l266.level266_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
