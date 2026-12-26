From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3xw5_cover lin3xw5_quad lin3xw5_use lin3ya9_lcover lin3ya1_rung lin3ya1_cond lin3ex1_levels lin3ya3_z_xs4_line lin3ya7_rest lin3xx2_rest lin3xx2_cover lin3yb3_cover lin3h92_meter lin3e83_law.
From L3 Require lin3yb1_line lin3yb1_line2 lin3yb7_w_yb1_line3 lin3yb7_w_xy1_line4 lin3yb7_w_xy1_check lin3yb7_w_xy3_line lin3yb7_w_yb1_line5 lin3yb7_w_yb1_line6 lin3xy5_num lin3xy5_line.
From L3 Require Import lin3r_rules lin3e221_loop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3h92_meter.lastTurnL lin3h92_meter.measuredL lin3e83_law.pK.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation stepAt := lin3ex1_levels.stepAt.
Local Notation lineRests := lin3xw5_use.lineRests.
Local Notation LINE_quad := lin3xw5_quad.LINE_quad.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation rowsGapL4 := lin3yb7_w_xy1_line4.rowsGapL4.
Local Notation rootGap6 := lin3yb7_w_yb1_line6.rootGap6.
Local Notation rowsGapL5 := lin3yb7_w_yb1_line6.rowsGapL5.
(* lin3yb7_w_xy5_cover: THE LINE HAS NO STOP GAP.  k = level N = 1 mod 4, k >= 9.
   quad_pass     : LINE_quad gives LinePass (lin3xy5_line.band_pass), so LINE_rung does.   gap3_pass : every item of lineGap3 gives LinePass (LINE_two, LINE_four_low: lin3yb3_cover).
   line_stop_all : LineGood or leanStop, no gap.
   stop_off      : THE PLUG: under the rests of any list GT, stepAt, lineGap3 or GT gives stepAt or GT.
   line_level4s, line_level_occs, line_level6s : line_level4, line_level_occ, line_level6 without lineGap3.   sub6 : the shortest list lies in the list of line_level4.
   out97, out133 : the lists are false at 97 and 133; step97, step133: the machine's step there, from the general theorem.
   No hypothesis, no step bound.  Not a statement that the machine never halts. *)
Section Stop.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem quad_pass : LINE_quad k -> LinePass N.
Proof.
 intro Q. apply (lin3xy5_line.band_pass N K41 K9 (lin3xw5_cover.FD N K9)).
 pose proof (lin3xw2_cover.pK_pos k) as A0. unfold lin3xw5_quad.LINE_quad in Q. cbv zeta in Q. unfold lin3xy5_num.exactBand.
 revert Q A0. generalize (lin3h92_meter.measuredL k (lin3h92_meter.lastTurnL k)) (2^lin3e83_law.pK k)%Z. clear. intros. lia.
Qed.
Theorem gap3_pass : lineGap3 k -> LinePass N.
Proof. intros [G|[G|(G & _)]];[exact (lin3yb3_cover.line_two N K9 K41 G)|exact (lin3yb3_cover.line_four_low N K9 K41 G)|exact (quad_pass G)]. Qed.
Theorem line_stop_all : lin3xw5_cover.LineGood N \/ leanStop N.
Proof.
 destruct (lin3yb3_cover.line_stop9 N K9 K41) as [G|[G|G]];[left;exact G|left;left;exact (quad_pass G)|right;exact (lin3xx2_cover.lean_kind N K9 K41 G)].
Qed.
End Stop.
Theorem stop_off GT k : 9<=k -> k mod 4=1 -> lineRests GT k -> stepAt k \/ lineGap3 k \/ GT k -> stepAt k \/ GT k.
Proof.
 intros K9 K41 (R & _) [S|[G|G]];[left;exact S| |right;exact G].
 pose proof (lin3yb1_line.level_four k K9) as E. pose proof (gap3_pass (k-4)) as P. rewrite E in P.
 destruct (R (P K9 K41 G)) as [S|S];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact S].
Qed.
Theorem line_level4s k : 9<=k -> k mod 4=1 -> stepAt k \/ rootGap2 k \/ rowsGapL4 k.
Proof. intros K9 K41. exact (stop_off _ k K9 K41 (lin3yb7_w_xy1_line4.line_rests4 k K9 K41) (lin3yb7_w_xy1_line4.line_level4 k K9 K41)). Qed.
Theorem line_level_occs k : 9<=k -> k mod 4=1 -> stepAt k \/ lin3yb7_w_xy3_line.rootGapOcc k \/ rowsGapL4 k.
Proof. intros K9 K41. exact (stop_off _ k K9 K41 (lin3yb7_w_xy3_line.line_rests5 k K9 K41) (lin3yb7_w_xy3_line.line_level_occ k K9 K41)). Qed.
Theorem line_level6s k : 9<=k -> k mod 4=1 -> stepAt k \/ rootGap6 k \/ rowsGapL5 k.
Proof. intros K9 K41. exact (stop_off _ k K9 K41 (lin3yb7_w_yb1_line6.line_rests6 k K9 K41) (lin3yb7_w_yb1_line6.line_level6 k K9 K41)). Qed.
Theorem sub4 k : rootGap2 k \/ rowsGapL4 k -> lineGap3 k \/ rootGap2 k \/ rowsGapL4 k.
Proof. tauto. Qed.
Theorem sub6 k : rootGap6 k \/ rowsGapL5 k -> rootGap2 k \/ rowsGapL4 k.
Proof.
 intros [G|(E & G)].
 - left. apply lin3yb7_w_yb1_line5.gap2_split. left. unfold lin3yb7_w_yb1_line6.rootGap6 in G. unfold lin3yb7_w_yb1_line5.rootGap5. tauto.
 - right. split;[exact E|exact (lin3yb7_w_yb1_line6.own5_in k G)].
Qed.
Theorem out97 : ~(rootGap6 97 \/ rowsGapL5 97).    Proof. intro G. exact (lin3yb7_w_xy1_check.line_false97 (sub6 97 G)). Qed.
Theorem out133 : ~(rootGap6 133 \/ rowsGapL5 133). Proof. intro G. exact (lin3yb7_w_xy1_check.line_false133 (sub6 133 G)). Qed.
Theorem step97 : stepAt 97.   Proof. destruct (line_level6s 97 ltac:(lia) eq_refl) as [S|G];[exact S|destruct (out97 G)]. Qed.
Theorem step133 : stepAt 133. Proof. destruct (line_level6s 133 ltac:(lia) eq_refl) as [S|G];[exact S|destruct (out133 G)]. Qed.
