(* lin3yb7_w_yb1_line9 (stage lin3yb1), header by work/lin3yb1/gen_line9.py, text by hand: THE LINE LEVEL WITH LEANING ROWS AND NO ROOT GAP.  k = 1 mod 4, k >= 9, m = rootM k.
   ownGap9 k   : GAP_rest (a missed row without a leaning law) or GAP_two_gone9 (root 4m+15 with 15 A <= 352 X, row two missed and its marker 0 spent), GAP_edge, GAP_carry_top / _mid / _tied, GAP_two_tie, ROWGAP_date.  The spent rows (GAP_spent_high, GAP_spent_mid) go by lin3yb7_w_xz0_mid.spent_lawC.
   line_level9 : stepAt k, or rowsGapL9 k (a stop of the line with ownGap9).   line_free9 : ~ownGap9 k -> stepAt k.   line_rests9 : for the rung.
   own9_in     : ownGap9 lies in lin3yb7_w_yb1_line6.ownGap5.   own9_xy2 : it lies in lin3yb7_w_xy2_line.ownGap5, but for GAP_two_gone9 above 11/2 X.   own9_dec : decidable.
   It is lin3yb7_w_yb1_lineR.gapList at RG = rowGapS with the names spelt out (list9).   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e584_row lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3f27_link lin3f27_fold lin3x03_tape lin3x03_mid lin3x32_frame lin3x07_site lin3x10_leanroot lin3x31_empty lin3h68_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xg2_level lin3xw5_facts lin3xw5_cover lin3xw5_use lin3ya1_rung lin3ex1_levels lin3yb1_grow lin3yb1_own lin3yb1_root lin3yb1_cover.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
From L3 Require lin3yb1_line lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb1_step2 lin3yb1_low lin3yb1_grow2 lin3yb1_date lin3xf3_ofree lin3ya3_rows lin3ya7_third.
From L3 Require Import lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootGap := lin3yb1_root.rootGap.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lin3h68_root.rootDateL lastTurnL.
Local Notation ownGap := lin3yb1_line.ownGap.
Local Notation rowsGapL := lin3yb1_line.rowsGapL.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootPays := lin3yb1_root.rootPays.
Local Notation rowsBumpedG := lin3yb1_rows2.rowsBumpedG.
Local Notation row_tall := lin3yb1_kind2.row_tall.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
From L3 Require lin3yb7_w_yb1_ckind lin3yb1_grow3 lin3yb1_line2 lin3xx2_rest lin3xx2_cover lin3ya9_lcover lin3ya1_cond.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation low3 := lin3yb1_line2.low3.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
From L3 Require lin3yb7_w_yb1_line3 lin3yb7_w_xy1_ckind.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation GAP_carry_top := lin3yb7_w_yb1_line3.GAP_carry_top.
Local Notation GAP_carry_mid := lin3yb7_w_yb1_line3.GAP_carry_mid.
Local Notation GAP_carry_tied := lin3yb7_w_yb1_line3.GAP_carry_tied.
Local Notation GAP_carry_tall := lin3yb7_w_yb1_line3.GAP_carry_tall.
From L3 Require lin3yb7_w_xy1_line4 lin3e20_zone lin3e570_row lin3e41_fin lin3h22_values lin3xy2_step lin3xy2_low lin3yb7_w_xy2_kind lin3xw4_row lin3xv9_deep lin3xu2_core.
Local Notation ownGap4 := lin3yb7_w_xy1_line4.ownGap4.
Local Notation rowsGapL4 := lin3yb7_w_xy1_line4.rowsGapL4.
Local Notation rowsGivenM := lin3xy2_step.rowsGivenM.
From L3 Require lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_lineR lin3yb7_w_yb1_edge5 lin3yb7_w_yb1_line6 lin3yb7_w_xy2_line lin3yb7_w_yb1_ckind6 lin3yb1_kind lin3yb7_w_xz0_mid lin3e772_index.
Local Notation edge3 := lin3yb7_w_yb1_edge5.edge3.
Local Notation GAP_rest := lin3yb7_w_xy2_line.GAP_rest.
Local Notation GAP_two_gone9 := lin3yb7_w_yb1_lineR.GAP_two_gone9.
(* the row gaps left, and the law off them *)
Definition rowGapS (k m i:nat) : Prop := lin3yb7_w_xy2_kind.rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb7_w_yb1_ckind6.carryGap k m i.
Theorem lawS n m b i : ~rowGapS (level n) m i -> (b=true -> ~lin3yb7_w_yb1_kind9.goneAt (level n) m i) -> lin3yb1_date.lU (level n) m i<lin3yb1_date.lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xy2_kind.carryL (level n) m i) i.
Proof.
 intros NG Gn Lt.
 assert (Ds:{lin3yb1_kind.row_high2 (level n) m i \/ lin3yb1_kind.row_mid2 (level n) m i}+{~(lin3yb1_kind.row_high2 (level n) m i \/ lin3yb1_kind.row_mid2 (level n) m i)}) by (unfold lin3yb1_kind.row_high2,lin3yb1_kind.row_mid2;dec).
 destruct Ds as [Sp|Ns];[exact (lin3yb7_w_xz0_mid.spent_lawC n m b i Sp (fun E=>NG (or_intror (or_introl E))))|].
 apply lin3yb7_w_yb1_kind9.law9;[|exact Gn|exact Lt]. intros [G|[G|[G|[G|G]]]];[apply NG;left;exact G|apply NG;right;left;exact G|apply Ns;left;exact G|apply Ns;right;exact G|apply NG;right;right;exact G].
Qed.
Definition ownGap9 (k:nat) : Prop := let m:=rootM k in
 (GAP_rest k m \/ GAP_two_gone9 k m) \/ GAP_edge k m \/ (GAP_carry_top k m \/ GAP_carry_mid k m \/ GAP_carry_tied k m) \/ GAP_two_tie k m \/ ROWGAP_date k m.
Definition rowsGapL9 (k:nat) : Prop := lin3yb7_w_yb1_lineR.endsAt k /\ ownGap9 k.
Theorem list9 k : lin3yb7_w_yb1_lineR.gapList rowGapS k -> ownGap9 k.
Proof.
 unfold ownGap9,lin3yb7_w_yb1_lineR.gapList. cbv zeta. intros [(i & I & [G|[G|[G|[G|G]]]])|[G|[G|G]]];
 [left;left;exists i|right;left;exists i|do 2 right;left;left;exists i|do 2 right;left;right;left;exists i|do 2 right;left;right;right;exists i|left;right|do 3 right;left|do 4 right];first [exact (conj I G)|exact G].
Qed.
(* THE LIST LIES IN THE LIST OF line_level8 *)
Theorem own9_in k : 9<=k -> ownGap9 k -> lin3yb7_w_yb1_line6.ownGap5 k.
Proof.
 intros K9 G. unfold ownGap9 in G. unfold lin3yb7_w_yb1_line6.ownGap5. cbv zeta in *. destruct G as [[(i & I & (M & _))|(_ & (M & _))]|G];[left;exists i;exact (conj I M)|left;exists 0;split;[lia|exact M]|right;tauto].
Qed.
Theorem gap9_in k : 9<=k -> rowsGapL9 k -> lin3yb7_w_yb1_line6.rowsGapL5 k.
Proof. intros K9 (E & G). split;[exact E|exact (own9_in k K9 G)]. Qed.
Theorem own9_xy2 k : ownGap9 k -> lin3yb7_w_xy2_line.ownGap5 k \/ (GAP_two_gone9 k (rootM k) /\ (11*X k<2*rootX k)%Z).
Proof.
 intro G. unfold ownGap9 in G. unfold lin3yb7_w_xy2_line.ownGap5. cbv zeta in *. destruct G as [[G|G]|G];[left;left;left;exact G| |left;right;tauto].
 destruct (Z_le_gt_dec (2*rootX k) (11*X k)) as [H|H];[left;left;right|right;split;[exact G|lia]]. destruct G as ((T3 & Np & _) & G). exact (conj (conj T3 (conj Np H)) G).
Qed.
Definition own9_dec k : {ownGap9 k}+{~ownGap9 k}.
Proof.
 apply dec_or;[apply dec_or;[apply lin3yb7_w_xy2_line.restG_dec|]|].
 - apply dec_and.
   + unfold lin3yb7_w_yb1_edge5.edge3. apply dec_and;[apply Nat.eq_dec|apply dec_and;[destruct (lin3yb1_root.pays_dec k) as [P|P];[right;tauto|left;exact P]|apply Z_le_dec]].
   + unfold lin3yb7_w_xy2_kind.twoGone,lin3yb1_kind.row_miss. repeat first [apply dec_and|apply lt_dec|apply Nat.eq_dec|apply Z_lt_dec|apply Z_le_dec].
 - unfold GAP_edge,lin3yb7_w_yb1_line3.GAP_carry_top,lin3yb7_w_yb1_line3.GAP_carry_mid,lin3yb7_w_yb1_line3.GAP_carry_tied,GAP_two_tie,ROWGAP_date,lin3yb1_date.GAP_low_cut,lin3yb1_date.topDatesL,
  lin3yb7_w_yb1_ckind.carry_top,lin3yb7_w_yb1_ckind.carry_mid,lin3yb7_w_yb1_ckind.carry_tied,lin3yb1_kind.row_edge,lin3yb1_kind.row_carry. cbv zeta. dec.
Defined.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem off9 : 9<=k -> k mod 4=1 -> ~ownGap9 k -> lin3yb7_w_yb1_lineR.rowsOff N.
Proof.
 intros K9 K41 NG. apply (lin3yb7_w_yb1_lineR.offG rowGapS lawS);[intros k m i G;left;exact G|intros k m i G;do 2 right;exact G|exact K9|exact K41|]. intro G. exact (NG (list9 k G)).
Qed.
Lemma offs9 : 9<=k -> k mod 4=1 -> lin3yb7_w_yb1_lineR.rowsOff N \/ ownGap9 k.
Proof. intros K9 K41. destruct (own9_dec k) as [G|NG];[right;exact G|left;exact (off9 K9 K41 NG)]. Qed.
End Off.
(* THE LINE LEVEL *)
Theorem line_rests9 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests rowsGapL9 k.
Proof. exact (lin3yb7_w_yb1_lineR.line_restsR ownGap9 offs9 k). Qed.
Theorem line_level9 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ rowsGapL9 k.
Proof. exact (lin3yb7_w_yb1_lineR.line_levelR ownGap9 offs9 k). Qed.
Theorem line_free9 k : 9<=k -> k mod 4=1 -> ~ownGap9 k -> lin3ex1_levels.stepAt k.
Proof. intros K9 K41 NG. destruct (line_level9 k K9 K41) as [S|(_ & G)];[exact S|contradiction]. Qed.
