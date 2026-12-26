(* lin3yb7_w_yb1_line10 (stage lin3yb1), header by work/lin3yb1/gen_line10.py, text by hand: THE LINE LEVEL WITH CARRYING ROWS UP TO 5.5 X CLOSED.  k = 1 mod 4, k >= 9, m = rootM k.
   ownGap10 k   : lin3yb7_w_yb1_line9.ownGap9 without GAP_carry_mid, and with GAP_carry_over (a carrying row over 11/2 X) in place of GAP_carry_top.  The laws are lin3yb7_w_xz0_carry.carry_lawC / carry_owes, by lin3yb7_w_yb1_lineF.offF.
   line_level10 : stepAt k, or rowsGapL10 k (a stop of the line with ownGap10).   line_free10 : ~ownGap10 k -> stepAt k.   line_rests10 : for the rung.   own10_in : it lies in ownGap9.   own10_dec : decidable.
   No level by itself, no step bound, not a statement that the machine never halts. *)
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
From L3 Require lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_lineR lin3yb7_w_yb1_lineF lin3yb7_w_yb1_line9 lin3yb7_w_yb1_edge5 lin3yb7_w_xy2_line lin3yb7_w_yb1_ckind6 lin3yb7_w_xz0_carry.
Local Notation row_carry := lin3yb1_kind.row_carry.
Local Notation GAP_rest := lin3yb7_w_xy2_line.GAP_rest.
Local Notation GAP_two_gone9 := lin3yb7_w_yb1_lineR.GAP_two_gone9.
(* a carrying row over 5.5 X *)
Definition carry_over (k m i:nat) : Prop := row_carry k m i /\ (11*4^Z.of_nat (lin3yb1_date.lSz k i)<2*lin3yb1_date.lP k i (lin3yb1_date.lU k m i))%Z.
Definition GAP_carry_over (k m:nat) : Prop := exists i,i+5<=k /\ carry_over k m i.
Definition rowGapT (k m i:nat) : Prop := lin3yb7_w_xy2_kind.rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ carry_over k m i \/ lin3yb7_w_yb1_ckind.carry_tied k m i.
Theorem lawT n m b i : 9<=level n -> i+5<=level n -> ~rowGapT (level n) m i -> (b=true -> ~lin3yb7_w_yb1_kind9.goneAt (level n) m i) -> lin3yb1_date.lU (level n) m i<lin3yb1_date.lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xy2_kind.carryL (level n) m i) i.
Proof.
 intros K9 _ NG Gn Lt.
 assert (Dc:{row_carry (level n) m i}+{~row_carry (level n) m i}) by (unfold lin3yb1_kind.row_carry;dec).
 destruct Dc as [Rc|Nc].
 - apply lin3yb7_w_xz0_carry.carry_lawC;[lia|exact Rc| |intro E;apply NG;right;left;exact E]. apply Z.nlt_ge. intro H. apply NG. do 2 right;left. exact (conj Rc H).
 - apply lin3yb7_w_yb1_line9.lawS;[|exact Gn|exact Lt]. intros [G|[G|[G|[G|G]]]];[apply NG;left;exact G|apply NG;right;left;exact G|exact (Nc (proj1 G))|exact (Nc (proj1 G))|exact (Nc (proj1 G))].
Qed.
Lemma flagT k m i : lin3yb7_w_xy2_kind.carryL k m i=true -> row_carry k m i.
Proof.
 intro C. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C Nm]. apply Bool.negb_true_iff in Nm. unfold lin3yb7_w_yb1_ckind.carryN,lin3yb7_w_yb1_ckind.tieN,lin3yb7_w_yb1_ckind.paidN in C. apply andb_prop in C as [C Q3]. apply andb_prop in C as [T Pb]. apply Nat.eqb_eq in Q3. apply Bool.negb_true_iff in T,Pb. apply Nat.eqb_neq in T. apply Z.leb_gt in Pb.
 pose proof (lin3yb1_date.date_dead k m i) as Dd. assert (Lt:lin3yb1_date.lU k m i<lin3yb1_date.lM k m i) by lia. split;[exact Lt|]. split;[|exact Q3].
 apply Z.nlt_ge. intro A. exact (lin3yb7_w_xy2_kind.miss_false _ _ _ Nm (conj Lt (conj A Pb))).
Qed.
Lemma goneT k m i : lin3yb7_w_xy2_kind.carryL k m i=true -> lin3yb7_w_yb1_kind9.goneAt k m (S i) -> rowGapT k m (S i).
Proof.
 intros C (Ms & Ev & Lo & Sp). left. split;[exact Ms|]. do 2 right. split;[exact Ev|]. split;[exact Lo|right]. split;[|exact Sp].
 exists i. split;[reflexivity|]. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C _]. exact C.
Qed.
Definition ownGap10 (k:nat) : Prop := let m:=rootM k in
 (GAP_rest k m \/ GAP_two_gone9 k m) \/ GAP_edge k m \/ (GAP_carry_over k m \/ GAP_carry_tied k m) \/ GAP_two_tie k m \/ ROWGAP_date k m.
Definition rowsGapL10 (k:nat) : Prop := lin3yb7_w_yb1_lineR.endsAt k /\ ownGap10 k.
Theorem list10 k : lin3yb7_w_yb1_lineR.gapList rowGapT k -> ownGap10 k.
Proof.
 unfold ownGap10,lin3yb7_w_yb1_lineR.gapList. cbv zeta. intros [(i & I & [G|[G|[G|G]]])|[G|[G|G]]];
 [left;left;exists i|right;left;exists i|do 2 right;left;left;exists i|do 2 right;left;right;exists i|left;right|do 3 right;left|do 4 right];first [exact (conj I G)|exact G].
Qed.
Theorem own10_in k : ownGap10 k -> lin3yb7_w_yb1_line9.ownGap9 k.
Proof.
 unfold ownGap10,lin3yb7_w_yb1_line9.ownGap9. cbv zeta. intros [G|[G|[[(i & I & (Rc & H))|G]|G]]];[left;exact G|right;left;exact G| |do 2 right;left;do 2 right;exact G|do 3 right;exact G].
 do 2 right;left;left. exists i. split;[exact I|]. split;[exact Rc|left;exact H].
Qed.
Theorem gap10_in k : rowsGapL10 k -> lin3yb7_w_yb1_line9.rowsGapL9 k.
Proof. intros (E & G). exact (conj E (own10_in k G)). Qed.
Definition own10_dec k : {ownGap10 k}+{~ownGap10 k}.
Proof.
 apply dec_or;[apply dec_or;[apply lin3yb7_w_xy2_line.restG_dec|]|].
 - apply dec_and.
   + unfold lin3yb7_w_yb1_edge5.edge3. apply dec_and;[apply Nat.eq_dec|apply dec_and;[destruct (lin3yb1_root.pays_dec k) as [P|P];[right;tauto|left;exact P]|apply Z_le_dec]].
   + unfold lin3yb7_w_xy2_kind.twoGone,lin3yb1_kind.row_miss. repeat first [apply dec_and|apply lt_dec|apply Nat.eq_dec|apply Z_lt_dec|apply Z_le_dec].
 - unfold GAP_edge,GAP_carry_over,carry_over,lin3yb7_w_yb1_line3.GAP_carry_tied,GAP_two_tie,ROWGAP_date,lin3yb1_date.GAP_low_cut,lin3yb1_date.topDatesL,lin3yb7_w_yb1_ckind.carry_tied,lin3yb1_kind.row_edge,lin3yb1_kind.row_carry. cbv zeta. dec.
Defined.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem off10 : 9<=k -> k mod 4=1 -> ~ownGap10 k -> lin3yb7_w_yb1_lineR.rowsOff N.
Proof.
 intros K9 K41 NG. apply (lin3yb7_w_yb1_lineF.offF rowGapT lin3yb7_w_xy2_kind.carryL lawT flagT);[|exact goneT|exact K9|exact K41|intro G;exact (NG (list10 k G))].
 intros k0 m i C E. do 3 right. exact (conj (flagT _ _ _ C) E).
Qed.
Lemma offs10 : 9<=k -> k mod 4=1 -> lin3yb7_w_yb1_lineR.rowsOff N \/ ownGap10 k.
Proof. intros K9 K41. destruct (own10_dec k) as [G|NG];[right;exact G|left;exact (off10 K9 K41 NG)]. Qed.
End Off.
(* THE LINE LEVEL *)
Theorem line_rests10 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests rowsGapL10 k.
Proof. exact (lin3yb7_w_yb1_lineR.line_restsR ownGap10 offs10 k). Qed.
Theorem line_level10 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ rowsGapL10 k.
Proof. exact (lin3yb7_w_yb1_lineR.line_levelR ownGap10 offs10 k). Qed.
Theorem line_free10 k : 9<=k -> k mod 4=1 -> ~ownGap10 k -> lin3ex1_levels.stepAt k.
Proof. intros K9 K41 NG. destruct (line_level10 k K9 K41) as [S|(_ & G)];[exact S|contradiction]. Qed.
