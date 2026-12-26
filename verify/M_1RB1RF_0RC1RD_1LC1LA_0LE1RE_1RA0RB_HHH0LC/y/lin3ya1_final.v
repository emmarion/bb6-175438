(* lin3ya1_final (stage lin3ya1, by hand): THE FINAL FORM OF THE CONDITIONAL THEOREM.  One theorem per route, one for all levels, and the two statements about the machine.
   reg_or_gapF   pinch and fold, k mod 4 = 2, 3   : stepAt k or regGapF k.      Stop: lin3xw6's cover, lin3xw2's ladder; root and rows: lin3ya6_level3.
   child_or_gapF the child,      k mod 4 = 0      : stepAt k or childGapF k.    Stop: lin3ya9 and lin3xw2, as StopM and as RearStop (rear_coverF); root and rows: lin3xw1, lin3ya4 (missing root: lin3ya4_cover3).
   line_or_gapF  the line,       k mod 4 = 1      : stepAt k or lineGapF k or GT k, from lineRests GT k (the line's root and rows; lin3yb1's line_rests has this type).
   Every gap is a statement about k alone, in integers computed from k; one exception: rowsGapL also says that one of the line's endings (LinePass, lateStop, goneStop) holds, and ownGap, its other half, is in numbers.  CrossFour's gap is stated once (fourGap): a residue condition picks the origin's last turn and token.
   rowDate: number facts about the dates of the rows that nobody has proved; NOT a gap of the tape laws.  It stands apart in every list.
   Every good case is stepAt, a run of the machine.  StopM and RearStop are used only together with the root they are read at.
   A reduction.  Nothing here says that a gap is empty, or that the machine never halts.  No level, no step bound.
   lineGT, line_law: the line's root and rows from lin3yb1_line.line_rests.  Sections 5 to 7 have NO hypothesis on a route:
   level_or_gap (all k >= 9: stepAt k or gapK k), halt_in_named (a halt gives k >= 287 in gapK), never_halts_unless and never_halts_no_gap (their hypothesis is that the gaps are paid, or empty, from 287 on).
*)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3xv1_cover lin3xv1_next lin3xv1_kid lin3xv1_kidm lin3xv2_cover lin3xv3_cover lin3xv3_lwin lin3xv6_cover lin3xv9_cover lin3xw8_cover lin3xw6_chain lin3xw6_cover lin3xw2_num lin3xw2_kid lin3xw2_cover lin3xw2_side lin3xw2_test lin3xw2_line lin3xw5_cover lin3xw5_quad lin3xw5_use lin3xw1_cover lin3xw1_two.
From L3 Require lin3ya4_cover2 lin3ya4_cover3 lin3ya4_miss0 lin3ya4_miss2 lin3xs6_z_f10_guard lin3ya4_prod lin3ya4_rear0 lin3ya4_rear4 lin3ya4_rear5 lin3ya5_cover lin3ya5_side lin3ya6_level3 lin3ya6_miss lin3ya6_lcover lin3ya7_rest lin3ya9_kid lin3ya9_lkid lin3ya9_test lin3ya9_lline lin3ya9_lcover lin3ya9_kcover lin3ya9_cover lin3ya0_free.
From L3 Require lin3yb1_line lin3yb1_root.
From L3 Require lin3ya3_z_xs4_line lin3ya8_z_xu1_kid lin3ya8_z_xs4_kid lin3ya8_z_xu6_kid lin3xs4_kid lin3y03_num lin3y03_kid lin3h92_meter lin3e699_guard lin3e699_pin lin3e83_law lin3e35_kap lin3e787_stop lin3e671_law lin3x05_guard lin3e223_place lin3i22_rear lin3v05_end.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex1_levels lin3ya1_cond lin3ya1_parts lin3ya1_gaps lin3ya1_all lin3ya1_open lin3ya1_list3.
Local Open Scope nat_scope.
Local Notation quadLeft := lin3ya5_cover.quadLeft.
Local Notation rungLeft := lin3xw2_cover.rungLeft.
Local Notation pK := lin3e83_law.pK.
Local Notation PK := lin3e35_kap.PK.
Local Notation measured := lin3e699_pin.measured.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Notation StopM := lin3ya8_z_xu1_kid.StopM.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK lin3h92_meter.lastTurnL lin3h92_meter.measuredL lin3e35_kap.PK.
Lemma level_five k : 9<=k -> level (S (k-5))=k. Proof. unfold level. lia. Qed.
(* 1. CROSSFOUR, ALL FOUR ROUTES.  60/13 < 2^pK / w < 19208/4091, w = 1021*256*1021*y, and the deficit chain of the token t does not land *)
Definition chainGap (k:nat) (y t:Z) : Prop :=
 (60*(1021*256*1021*y)<13*2^pK k /\ 4091*2^pK k<19208*(1021*256*1021*y))%Z /\ lin3xw6_chain.chainF k (PK k) (PK k) (PK k-1) (lin3xv3_lwin.dfOf k t)=None.
Definition fourGap (k:nat) : Prop :=
 if Nat.eqb (k mod 4) 1 then chainGap k (lin3h92_meter.measuredL k (lin3h92_meter.lastTurnL k)) (lin3ya9_lline.lateL k) else chainGap k (measured k (lastTurn k)) (lin3xv3_cover.lateT k).
Lemma four_plain k : k mod 4<>1 -> lin3xw6_cover.GAP_four_chain k -> fourGap k.
Proof. intros M H. unfold fourGap. rewrite (proj2 (Nat.eqb_neq _ _) M). exact H. Qed.
Lemma four_line k : k mod 4=1 -> lin3ya9_cover.LINE_four_chain k -> fourGap k.
Proof. intros M H. unfold fourGap. rewrite M. exact H. Qed.
(* 2. PINCH AND FOLD *)
Definition stopGapF (k:nat) : Prop :=
 lin3xv1_cover.GAP_two k                                     (* CrossTwo between 60/13 and 19208/4091 *)
 \/ fourGap k                                                (* CrossFour *)
 \/ (lin3xv1_cover.GAP_merge_four k /\ rungLeft k)             (* MergeFour, k mod 8 <> 2, in a strip of the ladder *)
 \/ (lin3xv1_next.NEXT_merge_four_odd (k-4) /\ rungLeft k).    (* MergeFour, k mod 8 = 2, in a strip *)
Definition rootGapF (k:nat) : Prop :=
 lin3xv2_cover.GAP_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xw8_cover.GAP_cell_thin k \/ lin3xv9_cover.GAP_thin_odd k \/ lin3xv2_cover.GAP_miss_even k.
Definition rowGapF (k:nat) : Prop :=
 lin3ya6_lcover.GAP_missL k \/ lin3xv6_cover.GAP_edge k \/ lin3xv6_cover.GAP_spent_high k \/ lin3xv6_cover.GAP_carry_high k \/ lin3xv6_cover.GAP_two_tie k
 \/ lin3ya6_lcover.GAP_carry_upL k \/ lin3ya6_lcover.GAP_carry_nextL k \/ lin3ya6_lcover.GAP_carry_tallL k.
Definition rowDate (k:nat) : Prop := lin3xv6_cover.ROWGAP_date k.
Definition againGapF (k:nat) : Prop := (* occupied root at C = 3 mod 4 (row two read one call later), row two with marker 0 gone: paid and raised, or leaning *)
 lin3e671_law.rootDate k mod 4=3 /\ (4*lin3x05_guard.contact k<=23*4^Z.of_nat (lin3e223_place.upperP k))%Z /\
 ((lin3xv6_cover.paid k 0 /\ lin3xv6_cover.GAP_again_tall k) \/ lin3ya6_lcover.GAP_again_lean k).
Definition regGapF (k:nat) : Prop := stopGapF k \/ rootGapF k \/ rowGapF k \/ againGapF k \/ rowDate k.
Theorem stop_coverF n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> stopC n0 z \/ stopGapF (level (S n0)).
Proof.
 intros Kz Z1 M. pose proof (scale64 (level (S n0)) ltac:(clear - Kz;lia)) as P64. pose proof (lin3xw2_cover.pK_pos (level (S n0))) as A0.
 assert (N1:level (S n0) mod 4<>1) by (clear - M;lia). assert (E4:level (S n0)-4=S n0) by (unfold level;clear;lia).
 assert (St:forall mm,lin3ya3_z_xs4_stop.StopOK (S n0) z mm -> stopC n0 z) by (intros mm H;exists mm;exact H).
 assert (Go:(5*(1021*256*1021*measured (level (S n0)) (lastTurn (level (S n0))))<2^pK (level (S n0)) /\ 11*2^pK (level (S n0))<=75*(1021*256*1021*measured (level (S n0)) (lastTurn (level (S n0)))))%Z -> stopC n0 z \/ rungLeft (level (S n0))).
 { intro B. destruct (lin3xw2_cover.band_or_left _ B) as [D|D];[left;exact (St _ (lin3xw2_side.any_stop n0 z Kz Z1 P64 M D))|right;exact D]. }
 unfold stopGapF. rewrite E4. destruct (lin3xw6_cover.stop_cover6_next n0 z Kz Z1 P64 M) as [H|[H|[H|[H|H]]]].
 - left. destruct H as [H|(_ & _ & H)];exact (St _ (stop_new _ _ _ H)).
 - tauto.
 - right;right;left. exact (four_plain _ N1 H).
 - destruct (Go (proj2 H)) as [D|D];tauto.
 - assert (B:(5*(1021*256*1021*measured (level (S n0)) (lastTurn (level (S n0))))<2^pK (level (S n0)) /\ 11*2^pK (level (S n0))<=75*(1021*256*1021*measured (level (S n0)) (lastTurn (level (S n0)))))%Z).
   { destruct H as (_ & H). unfold lin3xv1_next.sliver in H. revert H A0. generalize (measured (level (S n0)) (lastTurn (level (S n0)))) (2^pK (level (S n0)))%Z. clear. intros y a H A0. destruct H as [H|[H|(H & _)]];lia. }
   destruct (Go B) as [D|D];tauto.
Qed.
Lemma row_splitF k : lin3ya6_lcover.ROWGAPL k -> rowGapF k \/ rowDate k. Proof. unfold lin3ya6_lcover.ROWGAPL,rowGapF,rowDate. tauto. Qed.
Theorem pinch_fold_or_gapF n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> regStep n0 z \/ regGapF (level (S n0)).
Proof.
 intros Kz Z1 M. unfold regGapF. destruct (stop_coverF n0 z Kz Z1 M) as [St|G];[|right;left;exact G].
 destruct (lin3ya6_level3.level_or_gap3 n0 z Kz Z1 M (scale64 (level (S n0)) ltac:(clear - Kz;lia)) St) as [S|[G|[G|G]]];[left;exact S|right;right;left;exact G| |right;right;right;right;left;exact G].
 destruct (row_splitF _ G) as [R|R];tauto.
Qed.
Theorem reg_or_gapF k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k \/ regGapF k.
Proof.
 intros K M. pose proof (level_five k K) as E.
 destruct (pinch_fold_or_gapF (k-5) (k-7) ltac:(rewrite E;clear - K;lia) ltac:(clear - K;lia) ltac:(rewrite E;exact M)) as [S|G];[left;exact (reg_stepAt k K M S)|right;rewrite E in G;exact G].
Qed.
(* 3. THE CHILD *)
Definition kidStopF (k:nat) : Prop :=
 lin3xv1_kid.KID_two k                                       (* CrossTwo *)
 \/ fourGap k                                                (* CrossFour *)
 \/ (lin3xv1_kid.KID_merge_four k /\ rungLeft k)               (* MergeFour in a strip of the ladder *)
 \/ lin3xv1_kidm.KID_toll k.                                 (* the last marker's toll *)
Definition kidRowF (k:nat) : Prop :=
 lin3xw1_cover.KID_lean k \/ lin3xv6_cover.GAP_edge k \/ lin3xv6_cover.GAP_spent_high k \/ lin3xv6_cover.GAP_carry_high k \/ lin3xw1_cover.KID_three_even k \/ lin3xw1_cover.KID_carry_up k.
Definition childGapF (k:nat) : Prop := kidStopF k \/ kidRowF k \/ lin3xw1_cover.KIDTWO k \/ lin3ya4_cover3.KIDROOT3 k \/ rowDate k.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypotheses (Kz:k=z+7) (Z1:1<=z) (K4:k mod 4=0).
Lemma k_sev : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma k_pay : (64<=pK k)%Z. Proof. exact (scale64 k k_sev). Qed.
(* the stop over the root behind the shorter child, CrossFour (cascade and late) and the ladder *)
Theorem rear_cross : lin3xv3_site.fourDrop k (lastTurn k) -> RearStop n (21+4*lastTurn k) (4*PK k+9).
Proof.
 intro B. pose proof (lin3ya9_test.drop_four k _ (lin3xw2_cover.pK_pos k) B) as St.
 apply (lin3ya4_rear4.rear_exitS n z Kz k_pay (lin3ya9_kid.crossKid n) _ _ (lin3xs4_kid.sizes_of n lin3y03_num.Four k_sev) (le_n _) (lin3ya8_z_xu6_kid.four_turns n z Kz) (lin3ya9_kid.cross_exit_kid n z Kz K4)).
 intros rear c Site. exact (lin3ya9_kid.cross_site n z rear c Kz K4 St B Site).
Qed.
Theorem rear_late : lin3xv3_cover.GAP_four_low k -> RearStop n (21+4*lastTurn k) (4*PK k+9) \/ fourGap k.
Proof.
 intro G. destruct (lin3xw6_chain.chainF k (PK k) (PK k) (PK k-1) (lin3xv3_lwin.dfOf k (lin3xv3_cover.lateT k))) as [es|] eqn:F.
 2:{ right. exact (four_plain k ltac:(rewrite K4;discriminate) (conj G F)). }
 left. destruct (lin3xw6_chain.chainF_cons _ _ _ _ _ _ F) as (e0 & es' & ->). pose proof (lin3xw6_chain.chainF_ok _ _ _ _ _ _ F) as W. pose proof (lin3ya9_cover.low_stop k (lin3xw2_cover.pK_pos k) G) as St.
 apply (lin3ya4_rear4.rear_exitS n z Kz k_pay (lin3ya9_lkid.lateKid n e0 es') _ _ (lin3xs4_kid.sizes_of n lin3y03_num.Four k_sev) (le_n _) (lin3ya8_z_xu6_kid.four_turns n z Kz) (lin3ya9_lkid.late_exit_kid n z e0 es' Kz K4 W)).
 intros rear c Site. exact (lin3ya9_lkid.late_site n z e0 es' Kz K4 W St (proj1 G) rear c Site).
Qed.
Theorem rear_rung : lin3xw2_num.rungDrop (lin3ya5_side.sideOf k) k (lastTurn k) -> RearStop n (21+4*lastTurn k) (4*PK k+9).
Proof.
 intro B. rewrite <-(lin3ya5_side.side_kid n k_sev K4) in B.
 apply (lin3ya4_rear4.rear_exitS n z Kz k_pay (lin3xw2_kid.quadKid n) _ _ (lin3xs4_kid.sizes_of n lin3y03_num.Four k_sev) (le_n _) (lin3ya8_z_xu6_kid.four_turns n z Kz) (lin3xw2_kid.any_exit_kid n z Kz K4 B)).
 intros rear c Site. exact (lin3xw2_kid.any_site n z rear c Kz K4 B Site).
Qed.
Theorem rear_coverF : (exists hh cb,RearStop n hh cb) \/ kidStopF k.
Proof.
 unfold kidStopF. destruct (lin3ya4_rear4.rear_cover n z Kz K4 k_pay) as [H|[H|[(H1 & H2)|(H1 & H2)]]];[tauto|tauto| |].
 - destruct (Z_lt_le_dec (4091*2^pK k) (19208*(1021*256*1021*measured k (lastTurn k)))) as [L|L];[|left;do 2 eexists;exact (rear_cross (conj L H2))].
   destruct (rear_late (conj H1 L)) as [R|R];[left;do 2 eexists;exact R|tauto].
 - destruct (lin3xw2_cover.left_band k H2) as (Lo & Hi). destruct (lin3xw2_cover.band_or_left k (conj Hi Lo)) as [B|B];[left;do 2 eexists;exact (rear_rung B)|tauto].
Qed.
Theorem kid_coverF : (exists hh cb,StopM n hh cb) \/ kidStopF k.
Proof.
 unfold kidStopF. destruct (lin3ya9_cover.kid_cover_chain n z Kz K4 k_pay) as [H|[H|[H|[(H1 & H2)|H]]]];[tauto|tauto|pose proof (four_plain k ltac:(rewrite K4;discriminate) H);tauto| |tauto].
 destruct (lin3xw2_cover.left_kid n z Kz K4 k_pay H2);tauto.
Qed.
Lemma kid_rowsF : lin3xw1_cover.KIDROWS k -> kidRowF k \/ rowDate k. Proof. unfold lin3xw1_cover.KIDROWS,kidRowF,rowDate. tauto. Qed.
(* lin3ya4_cover2.kid_short with the wider stop cover *)
Theorem kid_shortF : lin3xw1_cover.KID_short_one k ->
 (forall src,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src) \/ kidStopF k \/ lin3xw1_cover.KIDROWS k \/ lin3xw1_cover.KIDTWO k.
Proof.
 intros (M & Sh). destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold lin3xw1_cover.KIDTWO.
 destruct rear_coverF as [(hh & cb & St)|G];[|right;left;exact G].
 destruct (lin3xw1_cover.kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;right;left;exact R].
 destruct (lin3xv6_cover.kind_dec (lin3xv6_kind.kindOf k 0) lin3xu0_state.Carry) as [Cy|Nc];[right;right;right;left;exact (proj1 (lin3xv6_cover.kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (lin3xu0_row.rM k 0) (lin3xu0_row.rU k 0+5)) as [Nr|Far];[right;right;right;right;exact Nr|].
 destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). left. intros src Start Nx.
 exact (lin3ya4_rear5.gen_short_rear n0 z hh cb mg fr3 src Kz K4 Z1 k_pay C12 Cq M Sh St Two (Rw _ _ mg fr3 Mg (lin3xw1_two.two_ok k k_sev G Nc Far)) Start Nx).
Qed.
(* lin3ya4_cover3.kid_miss with the wider stop cover: the missing root, but for the thin rest missThin *)
Theorem kid_missF : lin3xw1_cover.KID_miss k ->
 (forall src,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src) \/ kidStopF k \/ lin3xw1_cover.KIDROWS k \/ lin3xw1_cover.KIDTWO k \/ lin3ya4_cover3.KID_miss_thin k.
Proof.
 intros Mi. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold lin3xw1_cover.KIDTWO.
 assert (Ms:lin3ya4_miss0.missing k) by (destruct Mi as (_ & H);exact H).
 destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & Big).
 destruct (lin3ya4_miss2.miss_cover 0 19 n0 ltac:(lia) k_sev Hr ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Ms) as [(B & f & gr & Ro & Gr & Rd)|Th];[|right;right;right;right;exact (conj Mi Th)].
 destruct rear_coverF as [(hh & cb & St)|G];[|right;left;exact G].
 destruct (lin3xw1_cover.kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;right;left;exact R].
 destruct (lin3xv6_cover.kind_dec (lin3xv6_kind.kindOf k 0) lin3xu0_state.Carry) as [Cy|Nc];[right;right;right;left;left;exact (proj1 (lin3xv6_cover.kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (lin3xu0_row.rM k 0) (lin3xu0_row.rU k 0+5)) as [Nr|Far];[right;right;right;left;right;exact Nr|].
 destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). left. intros src Start Nx.
 exact (lin3ya4_miss0.gen_left n0 z hh cb B f _ mg fr3 src Kz K4 Z1 k_pay C12 Cq Ms Ro (lin3ya4_miss2.law_of k B f gr k_sev Gr Rd) ltac:(clear -Big;lia) St Two (Rw _ _ mg fr3 Mg (lin3xw1_two.two_ok k k_sev G Nc Far)) Start Nx).
Qed.
End Kid.
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gapF n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> kidStep n0 z \/ childGapF (level (S n0)).
Proof.
 intros Kz Z1 K4. unfold childGapF,lin3ya4_cover3.KIDROOT3.
 assert (Seam:(forall src,c0 -[tm]->+ src -> lin3ya0_free.entryF n0 z src -> lin3ya8_z_xs4_kid.lineStep (S n0) z src) -> kidStep n0 z).
 { intros H src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)]. }
 pose proof (kid_coverF n0 z Kz K4) as St. pose proof (kid_rowsF n0) as Rs.
 destruct (lin3xw1_cover.kid_parts_cover n0 z Kz Z1) as [Pt|G].
 - destruct St as [(hh & cb & St)|G];[left|tauto]. apply Seam. intros src Start En. exact (lin3xw1_cover.kid_after_stop n0 z Kz Z1 K4 Pt hh cb src St Start En).
 - unfold lin3xw1_cover.KIDGAP,lin3xw1_cover.KIDROOT in G. destruct G as [G|[G|[[G|[G|[G|[G|G]]]]|G]]];[tauto|tauto|tauto|tauto| |tauto| |].
   + destruct (kid_shortF n0 z Kz Z1 K4 G) as [H|[H|[H|H]]];[left;exact (Seam H)|tauto|tauto|tauto].
   + destruct (kid_missF n0 z Kz Z1 K4 G) as [H|[H|[H|[H|H]]]];[left;exact (Seam H)|tauto|tauto|tauto|tauto].
   + destruct (lin3ya4_cover2.pair_step n0 z Kz Z1 K4 G) as [H|[H|H]];[tauto|tauto|]. destruct St as [(hh & cb & St)|St];[left|tauto].
     apply Seam. intros src Start En. exact (H hh cb src St Start En).
Qed.
Theorem child_or_gapF k : 9<=k -> k mod 4=0 -> stepAt k \/ childGapF k.
Proof.
 intros K M. pose proof (level_five k K) as E.
 destruct (kid_or_gapF (k-5) (k-7) ltac:(rewrite E;clear - K;lia) ltac:(clear - K;lia) ltac:(rewrite E;exact M)) as [S|G];[left;exact (kid_stepAt k K M S)|right;rewrite E in G;exact G].
Qed.
(* 4. THE LINE *)
Definition LINE_strip (k:nat) : Prop := lin3xw5_quad.LINE_quad k /\ lin3xw2_cover.rungStrip (lin3ya5_side.sideOf k) (2^pK k) (266864896*lin3h92_meter.measuredL k (lin3h92_meter.lastTurnL k)).
Definition lineGapF (k:nat) : Prop :=
 lin3xw5_cover.LINE_two k (* CrossTwo *) \/ fourGap k (* CrossFour *) \/ LINE_strip k (* MergeFour in a strip *) \/ lin3xw5_cover.LINE_lean k. (* the lean band without an ending *)
Theorem line_strip N : 9<=level N -> level N mod 4=1 -> lin3xw5_quad.LINE_quad (level N) -> lin3ya3_z_xs4_line.LinePass N \/ LINE_strip (level N).
Proof.
 intros K9 K41 Q. pose proof (lin3xw5_cover.FD N K9) as Fd. pose proof (lin3xw2_cover.pK_pos (level N)) as A0.
 assert (Bd:(11*2^pK (level N)<=75*(266864896*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))) /\ 5*(266864896*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N)))<2^pK (level N))%Z).
 { unfold lin3xw5_quad.LINE_quad in Q. cbv zeta in Q. revert Q A0. generalize (lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))) (2^pK (level N))%Z. clear. intros. lia. }
 destruct (lin3xw2_cover.rung_or_strip (lin3ya5_side.sideOf (level N)) _ _ A0 (proj1 Bd) (proj2 Bd)) as [B|(B & _)];[left|right;exact (conj Q B)].
 exact (lin3xw2_line.line_any_pass N K41 K9 Fd (lin3xw2_test.line_rung N K9 K41 Fd B)).
Qed.
Theorem line_or_gapF GT k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests GT k -> stepAt k \/ lineGapF k \/ GT k.
Proof.
 intros K M R. unfold lineGapF. destruct (lin3ya9_cover.line_off_gaps5 GT k K M R) as [S|[[G|[G|[G|G]]]|G]];[tauto|tauto|pose proof (four_line k M G);tauto| |tauto|tauto].
 assert (E:level (k-4)=k) by (unfold level;clear - K;lia). pose proof (line_strip (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as Q. rewrite E in Q. destruct (Q G) as [P|P];[|tauto].
 destruct R as (R & _). destruct (R P) as [S|S];[left;exact (line_stepAt k K M S)|tauto].
Qed.
Definition LineLaw (GT:nat->Prop) : Prop := forall k,9<=k -> k mod 4=1 -> lin3xw5_use.lineRests GT k.
(* the line's root and rows (lin3yb1) *)
Definition lineGT (k:nat) : Prop := lin3yb1_root.rootGap k \/ lin3yb1_line.rowsGapL k.
Definition line_law : LineLaw lineGT := lin3yb1_line.line_rests.
Definition lineGapK (k:nat) : Prop := lineGapF k \/ lineGT k.
Theorem line_or_gapK k : 9<=k -> k mod 4=1 -> stepAt k \/ lineGapK k. Proof. intros K M. exact (line_or_gapF lineGT k K M (line_law k K M)). Qed.
(* 5. ONE PLACE PER ROUTE WHERE THE COVER IS PLUGGED IN.  Everything below uses only childIn, lineIn, regIn and the gap names childG, lineG, regG:
   for a smaller cover change the name and the theorem on that route's line, nothing else *)
Definition Route (P G:nat->Prop) : Prop := forall k,9<=k -> P k -> stepAt k \/ G k.
Definition childG : nat->Prop := childGapF.   Definition childIn : Route (fun k=>k mod 4=0) childG := child_or_gapF.
Definition lineG : nat->Prop := lineGapK.     Definition lineIn : Route (fun k=>k mod 4=1) lineG := line_or_gapK.
Definition regG : nat->Prop := regGapF.       Definition regIn : Route (fun k=>k mod 4=2 \/ k mod 4=3) regG := reg_or_gapF.
(* 6. EVERY LEVEL *)
Definition gapK (k:nat) : Prop := match k mod 4 with 0 => childG k | 1 => lineG k | _ => regG k end.
Theorem level_or_gap k : 9<=k -> stepAt k \/ gapK k.
Proof.
 intros K. pose proof (childIn k K) as Ch. pose proof (lineIn k K) as Ln. pose proof (regIn k K) as Rg. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B. unfold gapK.
 cbv beta in Ch,Ln,Rg. destruct (k mod 4) as [|[|m]];[exact (Ch eq_refl)|exact (Ln eq_refl)|]. apply Rg. clear - B. lia.
Qed.
Lemma from_nine k : 287<=k -> 9<=k. Proof. exact (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl)). Qed.
(* 7. THE MACHINE.  What a halt would mean: some level from 287 on is in one of the named gaps *)
Theorem halt_in_named : halts tm c0 -> exists k,287<=k /\ gapK k.
Proof. exact (halt_in_gap _ finalR3 finalL3 finalR3_sound finalL3_sound (fun k K=>or_intror (level_or_gap k (from_nine k K)))). Qed.
(* a level in a gap may be paid by a stored table that the final lists accept, or by its own step *)
Theorem never_halts_unless : (forall k,287<=k -> gapK k -> coverP finalR3 finalL3 k \/ stepAt k) -> ~halts tm c0.
Proof.
 intros G Hh. destruct (halt_in_gap (fun _=>False) finalR3 finalL3 finalR3_sound finalL3_sound) as (k & _ & F);[|exact Hh|exact F]. intros k K.
 destruct (level_or_gap k (from_nine k K)) as [C|C];[right;left;exact C|]. destruct (G k K C) as [C'|C'];[left;exact C'|right;left;exact C'].
Qed.
Theorem never_halts_no_gap : (forall k,287<=k -> ~gapK k) -> ~halts tm c0. Proof. intros G Hh. destruct (halt_in_named Hh) as (k & K & H). exact (G k K H). Qed.
