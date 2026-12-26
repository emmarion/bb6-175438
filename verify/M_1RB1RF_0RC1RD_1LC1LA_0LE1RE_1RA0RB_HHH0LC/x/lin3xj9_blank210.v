From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xj9_blank209 lin3xi0_l210.
Local Open Scope nat_scope.
(* lin3xj9_blank210 (written by work/lin3xj9/gen_join.py).  LEVEL 210 FROM THE BLANK TAPE, NO PREMISE: lin3xj9_blank209.twohundrednine_closed, then
   lin3xi0_l210.twohundredten_from_entry. *)
Theorem twohundredten_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 206 204 false (lin3v05_end.Wk 207 204) dst.
Proof.
 destruct lin3xj9_blank209.twohundrednine_closed as (src & Start & Nx0).
 destruct (lin3xi0_l210.twohundredten_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
