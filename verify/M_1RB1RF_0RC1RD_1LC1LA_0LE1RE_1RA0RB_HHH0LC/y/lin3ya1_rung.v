(* lin3ya1_rung (stage lin3ya1, by hand): THE NAMED GAPS WITH lin3xw2's LADDER: every place where a gap said quadLeft (the shorter child has no room) now says rungLeft, a few thin strips.
   Pinch and fold: stop_covered6 (stopC or stopGap6), then lin3ya6's level_or_gap as in lin3ya1_open: reg_or_gap6 concludes stepAt.
   Child: kid_cover_rung with lin3xw1's kid_rest_cover: child_or_gap6 concludes stepAt.   Line: LINE_quad shrinks to LINE_rung (line_quad_rung gives LinePass, not only LineStopAt): line_off_gaps6 concludes stepAt.

   The theorems hold for any sound lists of checkers, and are given at finalR, finalL.
   A reduction with one hypothesis, the line's root and rows.  Nothing here says that a gap is empty, or that the machine never halts.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3xv1_cover lin3xv8_cover lin3ya5_cover lin3ya5_side lin3ya5_price lin3xv1_kid lin3xv1_kidm lin3xw2_num lin3xw2_cover lin3xw2_side lin3xw2_test lin3xw2_line lin3xw5_cover lin3xw5_quad lin3xw1_cover lin3ya6_level lin3ya7_rest lin3ya3_z_xs4_line lin3ya8_z_xu1_kid lin3h92_meter lin3e699_guard lin3e699_pin lin3e83_law.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex1_levels lin3xw5_use lin3ya9_lcover lin3ya1_cond lin3ya1_parts lin3ya1_gaps lin3ya1_all lin3ya1_open lin3ya1_named lin3ya1_list.
Local Open Scope nat_scope.
Local Notation quadLeft := lin3ya5_cover.quadLeft.
Local Notation rungLeft := lin3xw2_cover.rungLeft.
Local Notation pK := lin3e83_law.pK.
Local Notation measured := lin3e699_pin.measured.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK lin3h92_meter.lastTurnL lin3h92_meter.measuredL.
Lemma level_five k : 9<=k -> level (S (k-5))=k. Proof. unfold level. lia. Qed.
(* 1. PINCH AND FOLD *)
Definition stopGap6 (k:nat) : Prop :=
 lin3xv1_cover.GAP_two k \/ lin3xv8_cover.GAP_four_nest k
 \/ (lin3xv1_cover.GAP_merge_four k /\ rungLeft k) \/ (lin3ya5_cover.GAP_odd k /\ rungLeft k) \/ (GAP_sliver k /\ rungLeft k).
Theorem stop_covered6 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> stopC n0 z \/ stopGap6 (level (S n0)).
Proof.
 intros Kz Z1 M. pose proof (scale64 (level (S n0)) ltac:(clear - Kz;lia)) as P64.
 assert (Tr:quadLeft (level (S n0)) -> stopC n0 z \/ rungLeft (level (S n0))) by (intro L;destruct (lin3xw2_cover.left_reg n0 z Kz Z1 P64 M L) as [H|H];[left;eexists;exact H|right;exact H]).
 unfold stopGap6. destruct (stop_covered5 n0 z Kz Z1 M) as [H|[H|[H|[H|[H|H]]]]];[tauto|tauto|tauto| | |].
 - destruct (Tr (proj2 H)) as [R|R];[left;exact R|right;right;right;left;exact (conj (proj1 H) R)].
 - assert (Bd:(5*(1021*256*1021*measured (level (S n0)) (lastTurn (level (S n0))))<2^pK (level (S n0)) /\ 11*2^pK (level (S n0))<=75*(1021*256*1021*measured (level (S n0)) (lastTurn (level (S n0)))))%Z)
     by (pose proof (lin3xw2_cover.pK_pos (level (S n0))) as A0;destruct H as (_ & H);cbv zeta in H;clear - H A0;lia).
   destruct (lin3xw2_cover.band_or_left _ Bd) as [B|B];[left;eexists;exact (lin3xw2_side.any_stop n0 z Kz Z1 P64 M B)|right;right;right;right;left;exact (conj H B)].
 - destruct (Tr (proj2 (proj2 (proj2 H)))) as [R|R];[left;exact R|right;right;right;right;right;exact (conj H R)].
Qed.
Definition regGap6 (k:nat) : Prop := stopGap6 k \/ rootGap4 k \/ rowGap k \/ againTall k \/ rowDate k.
Theorem pinch_fold_or_gap6 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> regStep n0 z \/ regGap6 (level (S n0)).
Proof.
 intros Kz Z1 M. unfold regGap6. destruct (stop_covered6 n0 z Kz Z1 M) as [St|G];[|right;left;exact G].
 destruct (lin3ya6_level.level_or_gap n0 z Kz Z1 M (scale64 (level (S n0)) ltac:(clear - Kz;lia)) St) as [S|[G|[G|G]]].
 - left. exact S.
 - right;right;left. exact G.
 - right;right;right. destruct (row_split _ z Kz Z1 G) as [R|R];[left;exact R|right;right;exact R].
 - right;right;right;right;left. exact G.
Qed.
Theorem reg_or_gap6 k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k \/ regGap6 k.
Proof.
 intros K M. pose proof (level_five k K) as E.
 destruct (pinch_fold_or_gap6 (k-5) (k-7) ltac:(rewrite E;clear - K;lia) ltac:(clear - K;lia) ltac:(rewrite E;exact M)) as [S|G];[left;exact (reg_stepAt k K M S)|right;rewrite E in G;exact G].
Qed.
(* 2. THE CHILD *)
Definition kidGap6 (k:nat) : Prop := lin3xv1_kid.KID_two k \/ lin3xv1_cover.GAP_four k \/ (lin3xv1_kid.KID_merge_four k /\ rungLeft k) \/ lin3xv1_kidm.KID_toll k.
Definition childGap6 (k:nat) : Prop := kidGap6 k \/ kidTape k \/ rowDate k.
Theorem child_or_gap6 k : 9<=k -> k mod 4=0 -> stepAt k \/ childGap6 k.
Proof.
 intros K M. pose proof (level_five k K) as E. assert (Kz:level (S (k-5))=k-7+7) by (rewrite E;clear - K;lia). assert (Z1:1<=k-7) by (clear - K;lia).
 pose proof (lin3xw2_cover.kid_cover_rung (S (k-5)) (k-7) Kz ltac:(rewrite E;exact M) (scale64 (level (S (k-5))) ltac:(rewrite E;clear - K;lia))) as St. rewrite E in St.
 pose proof (lin3xw1_cover.kid_rest_cover (k-5) (k-7) Kz Z1 ltac:(rewrite E;exact M)) as R. rewrite E in R.
 destruct (kid_cover _ (k-5) (k-7) (kidGap6 k) (lin3xw1_cover.KIDGAP k) St R) as [S|[G|G]];[left;exact (kid_stepAt k K M S)|right;left;exact G|right;right;exact (kid_split k (k-7) ltac:(clear - K;lia) Z1 G)].
Qed.
(* 3. THE LINE *)
Definition LINE_rung (k:nat) : Prop := lin3xw5_quad.LINE_quad k /\ lin3xw2_cover.rungStrip (lin3ya5_side.sideOf k) (2^pK k) (266864896*lin3h92_meter.measuredL k (lin3h92_meter.lastTurnL k)).
Theorem line_quad_rung N : 9<=level N -> level N mod 4=1 -> lin3xw5_quad.LINE_quad (level N) -> lin3ya3_z_xs4_line.LinePass N \/ LINE_rung (level N).
Proof.
 intros K9 K41 Q. pose proof (lin3xw5_cover.FD N K9) as Fd. pose proof (lin3xw2_cover.pK_pos (level N)) as A0.
 assert (Bd:(11*2^pK (level N)<=75*(266864896*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))) /\ 5*(266864896*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N)))<2^pK (level N))%Z).
 { unfold lin3xw5_quad.LINE_quad in Q. cbv zeta in Q. revert Q A0. generalize (lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))) (2^pK (level N))%Z. clear. intros. lia. }
 destruct (lin3xw2_cover.rung_or_strip (lin3ya5_side.sideOf (level N)) _ _ A0 (proj1 Bd) (proj2 Bd)) as [B|(B & _)];[left|right;exact (conj Q B)].
 exact (lin3xw2_line.line_any_pass N K41 K9 Fd (lin3xw2_test.line_rung N K9 K41 Fd B)).
Qed.
Definition lineGap6 (k:nat) : Prop := lin3xw5_cover.LINE_two k \/ LINE_four_low k \/ LINE_rung k \/ lin3xw5_cover.LINE_lean k.
Theorem line_off_gaps6 GT k : 9<=k -> k mod 4=1 -> lineRests GT k -> stepAt k \/ lineGap6 k \/ GT k.
Proof.
 intros K M R. destruct (line_off_gaps4 GT k K M R) as [S|[G|G]];[tauto| |tauto]. unfold lineGap4 in G. unfold lineGap6. destruct G as [G|[G|[G|G]]];[tauto|tauto| |tauto].
 assert (E:level (k-4)=k) by (unfold level;clear - K;lia). pose proof (line_quad_rung (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as Q. rewrite E in Q. destruct (Q G) as [P|P];[|tauto].
 destruct R as (R & _). destruct (R P) as [S|S];[left;exact (line_stepAt k K M S)|tauto].
Qed.
(* 4. EVERY LEVEL *)
Definition namedR (GT:nat->Prop) (k:nat) : Prop := match k mod 4 with 0 => childGap6 k | 1 => lineGap6 k \/ GT k | _ => regGap6 k end.
Theorem step_or_named6 GT k : 9<=k -> (k mod 4=1 -> lineRests GT k) -> stepAt k \/ namedR GT k.
Proof.
 intros K H. pose proof (child_or_gap6 k K) as Ch. pose proof (line_off_gaps6 GT k K) as Ln. pose proof (reg_or_gap6 k K) as Rg. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B. unfold namedR.
 destruct (k mod 4) as [|[|m]];[exact (Ch eq_refl)|exact (Ln eq_refl (H eq_refl))|]. apply Rg. clear - B. lia.
Qed.
Section Lists.
Variables (R:checkerR) (L:checkerL).
Hypotheses (SR:soundR R) (SL:soundL L).
Lemma cover_named GT k : 287<=k -> (k mod 4=1 -> coverP R L k \/ stepAt k \/ lineRests GT k) -> coverP R L k \/ stepAt k \/ namedR GT k.
Proof.
 intros K H. pose proof (k_nine k K) as K9. destruct (Nat.eq_dec (k mod 4) 1) as [E|E];[|right;exact (step_or_named6 GT k K9 (fun F=>match E F with end))].
 destruct (H E) as [C|[C|C]];[left;exact C|right;left;exact C|right;exact (step_or_named6 GT k K9 (fun _=>C))].
Qed.
Theorem halt_in_named6 GT : (forall k,287<=k -> k mod 4=1 -> coverP R L k \/ stepAt k \/ lineRests GT k) -> halts tm c0 -> exists k,287<=k /\ namedR GT k.
Proof. intro H. exact (halt_in_gap _ R L SR SL (fun k K=>cover_named GT k K (H k K))). Qed.
Theorem never_halts_unless6 GT :
 (forall k,287<=k -> k mod 4=1 -> coverP R L k \/ stepAt k \/ lineRests GT k) -> (forall k,287<=k -> namedR GT k -> coverP R L k \/ stepAt k) -> ~halts tm c0.
Proof.
 intros H G Hh. destruct (halt_in_gap (fun _=>False) R L SR SL) as (k & _ & F);[|exact Hh|exact F]. intros k K.
 destruct (cover_named GT k K (H k K)) as [C|[C|C]];[left;exact C|right;left;exact C|]. destruct (G k K C) as [C'|C'];[left;exact C'|right;left;exact C'].
Qed.
End Lists.
Definition halt_in_named6_final := halt_in_named6 finalR finalL finalR_sound finalL_sound.
Definition never_halts_unless6_final := never_halts_unless6 finalR finalL finalR_sound finalL_sound.
