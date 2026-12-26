From L3 Require lin3ex1_levels lin3ya1_cond lin3ya7_rest lin3ya7_exit lin3ya3_z_xs4_line lin3ya3_lstop lin3h05_origin.
From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e83_law lin3e221_loop lin3h92_meter lin3xw5_facts lin3xw5_cover lin3xw5_quad lin3xw5_use lin3ya9_lpass.
(* lin3ya9_lcover (stage lin3ya9, by hand): lin3xw5's LINE COVER WITH LINE_four CUT TO 60/13 < R < 19208/4091 (LINE_four_low) by the cascade law lin3ya9_lpass.line_four_drop.
   The good case is lin3xw5_cover.LineGood (LinePass, lateStop or goneStop), whose exits are not empty by lin3xw5_cover.good_exit and exit_alive; line_off_gaps4 concludes a machine step (stepAt).
   four_low_inside: the new gap lies in the old one; four_low_cut: what is gone is exactly the cascade band.  Exact integers, no test, no level cap, no number width.  Not a statement that the machine never halts. *)
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lastTurnL measuredL.
Definition LINE_four_low (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in (60*w<13*2^pK k /\ 4091*2^pK k<19208*w)%Z.
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem four_drop_line : fourDropL k -> lin3ya3_z_xs4_line.LinePass N.
Proof.
 intro B. pose proof (FD N K9) as Fd. exact (line_four_drop N K9 K41 Fd (band_spec N K9 Fd (YP N K9) B) B).
Qed.
Theorem four_or_low : LINE_four k -> lin3ya3_z_xs4_line.LinePass N \/ LINE_four_low k.
Proof.
 intros (H1 & H2). destruct (Z_lt_le_dec (4091*2^pK k) (19208*(266864896*measuredL k (lastTurnL k)))) as [L|L];[right;exact (conj H1 L)|left;exact (four_drop_line (conj L H2))].
Qed.
Theorem line_stop_cover4 : LineGood N \/ LINE_two k \/ LINE_four_low k \/ LINE_quad k \/ LINE_lean k.
Proof. pose proof (line_stop_cover_quad N K9 K41) as C. pose proof four_or_low as F. unfold LineGood in *. tauto. Qed.
Theorem line_stop_kinds4 : lin3ya3_lstop.LineStopAt N \/ LINE_two k \/ LINE_four_low k \/ LINE_quad k.
Proof.
 pose proof (line_stop_kinds_quad N K9 K41) as C. pose proof four_or_low as F.
 assert (Ps:lin3ya3_z_xs4_line.LinePass N -> lin3ya3_lstop.LineStopAt N) by (intro H;exists lin3ya3_lstop.KPass;exact H). tauto.
Qed.
Theorem four_low_inside : LINE_four_low k -> LINE_four k.
Proof. pose proof (YP N K9) as P. unfold LINE_four_low,LINE_four. cbv zeta. intros (A & B). split;[exact A|]. clear - P B. lia. Qed.
Theorem four_low_cut : LINE_four k -> (fourDropL k <-> ~LINE_four_low k).
Proof. unfold LINE_four_low,LINE_four,fourDropL. cbv zeta. intros (A & B). lia. Qed.
End Line.
Definition lineGap4 (k:nat) : Prop := LINE_two k \/ LINE_four_low k \/ LINE_quad k \/ LINE_lean k.
Theorem line_off_gaps4 GT k : 9<=k -> k mod 4=1 -> lineRests GT k -> lin3ex1_levels.stepAt k \/ lineGap4 k \/ GT k.
Proof.
 intros K M (P & L & G). assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (line_stop_cover4 (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as C. rewrite E in C. unfold LineGood in C.
 assert (S:lin3ya7_rest.stepFrom (k-4) -> lin3ex1_levels.stepAt k) by (intro H;exact (lin3ya1_cond.line_stepAt k K M H)). unfold lineGap4. tauto.
Qed.
