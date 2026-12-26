(* lin3yb7_w_yb1_line7s (stage lin3yb1): lin3yb7_w_yb1_line7.line_level7 WITHOUT THE STOP GAPS, by lin3yb7_w_xy5_cover.stop_off.
   line_level7s : k = 1 mod 4, k >= 9: stepAt k, or ROOT_three_high k, or a row gap (lin3yb7_w_yb1_line6.rowsGapL5 k).
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3ex1_levels lin3yb7_w_xy5_cover lin3yb1_line2 lin3yb7_w_yb1_line6 lin3yb7_w_yb1_line7.
From Coq Require Import Arith.
Local Open Scope nat_scope.
Theorem line_level7s k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lin3yb1_line2.ROOT_three_high k \/ lin3yb7_w_yb1_line6.rowsGapL5 k.
Proof. intros K9 K41. exact (lin3yb7_w_xy5_cover.stop_off _ k K9 K41 (lin3yb7_w_yb1_line7.line_rests7 k K9 K41) (lin3yb7_w_yb1_line7.line_level7 k K9 K41)). Qed.
