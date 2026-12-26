From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xo3_blank258 lin3xn3_l259.
Local Open Scope nat_scope.
(* lin3xo3_blank259 (written by work/lin3xo3/gen_join.py).  LEVEL 259 FROM THE BLANK TAPE, NO PREMISE: lin3xo3_blank258.twohundredfiftyeight_closed, then
   lin3xn3_l259.level259_from_entry. *)
Theorem twohundredfiftynine_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 255 253 false (lin3v05_end.Wk 256 253) dst.
Proof.
 destruct lin3xo3_blank258.twohundredfiftyeight_closed as (src & Start & Nx0).
 destruct (lin3xn3_l259.level259_from_entry src Start Nx0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
