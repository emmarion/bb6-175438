(* lin3xw5_use (stage lin3xw5, by hand): the line's stop cover in the form of the conditional theorem (lin3ya1_cond.stepAt): if each of the three endings has a rest at level k, the step holds or k is in a named stop gap.
   It is what `lineOwes GL GT` of lin3ya1_gaps asks, with GL discharged and the endings "late" and "gone" added.  Not a statement that the machine never halts. *)
From Coq Require Import Arith Lia.
From L3 Require lin3ex1_levels lin3ya1_cond lin3ya7_rest lin3ya3_z_xs4_line.
From L3 Require Import lin3e221_loop lin3xw5_cover lin3xw5_quad.
Local Open Scope nat_scope.
Definition lineGap (k:nat) : Prop := LINE_two k \/ LINE_four k \/ LINE_quad k \/ LINE_lean k.
(* what is owed after the stop: a step from each ending (lin3ya7_rest.pass_rest, late_rest, gone_rest give them for a stored root and table), or a gap GT of the root / the rows *)
Definition lineRests (GT:nat->Prop) (k:nat) : Prop := let N:=k-4 in
 (lin3ya3_z_xs4_line.LinePass N -> lin3ya7_rest.stepFrom N \/ GT k) /\ (lateStop N -> lin3ya7_rest.stepFrom N \/ GT k) /\ (lin3ya7_rest.goneStop N -> lin3ya7_rest.stepFrom N \/ GT k).
Theorem line_off_gaps GT k : 9<=k -> k mod 4=1 -> lineRests GT k -> lin3ex1_levels.stepAt k \/ lineGap k \/ GT k.
Proof.
 intros K M (P & L & G). assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (line_stop_cover_quad (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as C. rewrite E in C. unfold LineGood in C.
 assert (S:lin3ya7_rest.stepFrom (k-4) -> lin3ex1_levels.stepAt k) by (intro H;exact (lin3ya1_cond.line_stepAt k K M H)). unfold lineGap. tauto.
Qed.
