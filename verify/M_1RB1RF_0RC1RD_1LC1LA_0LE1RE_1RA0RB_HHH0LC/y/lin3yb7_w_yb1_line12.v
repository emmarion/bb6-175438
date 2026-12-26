(* lin3yb7_w_yb1_line12 (stage lin3yb1), written by work/lin3yb1/gen_lineT.py from lin3yb7_w_yb1_line11: THE LINE LEVEL, A CARRYING ROW UNDER A TIED ONE CLOSED.  k = 1 mod 4, k >= 9, m = rootM k.
   carry_low k m i : row i carries, row i+1 is tied and dated below 32k+1609 (its third is below 8k+400: it is not a listed row).   What is left of carry_tied; the weaker rowSizes of the low cut would remove it.
   ownGap12 k   : lin3yb7_w_yb1_line11.ownGap11 with GAP_carry_low in place of GAP_carry_tied.   The laws are the same (lin3yb7_w_xz0_flag.lawV); the raised tied row is lin3yb7_w_yb1_tied, by lin3yb7_w_yb1_lineT.offT.
   line_level12 : stepAt k, or rowsGapL12 k (a stop of the line with ownGap12).   line_free12 : ~ownGap12 k -> stepAt k.   line_rests12 : for the rung.   own12_in : it lies in ownGap11.   own12_dec : decidable.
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
From L3 Require lin3yb7_w_yb1_line10 lin3yb7_w_xz0_deep lin3yb7_w_xz0_flag lin3yb7_w_xz0_top.
From L3 Require lin3yb7_w_yb1_line11 lin3yb7_w_yb1_lineT.
Definition carry_low (k m i:nat) : Prop := lin3yb7_w_yb1_ckind.carry_tied k m i /\ lin3yb1_date.lU k m (S i)<32*k+1609.
Definition GAP_carry_low (k m:nat) : Prop := exists i,i+5<=k /\ carry_low k m i.
Definition rowGapW (k m i:nat) : Prop := lin3yb7_w_xy2_kind.rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ carry_low k m i.
(* a carrying row has its law whatever the row above is *)
Theorem lawW n m b i : 9<=level n -> i+5<=level n -> ~rowGapW (level n) m i -> (b=true -> ~lin3yb7_w_yb1_kind9.goneAt (level n) m i) -> lin3yb1_date.lU (level n) m i<lin3yb1_date.lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xz0_deep.carryV (level n) m i) i.
Proof.
 intros K9 I NG Gn Lt.
 assert (Dc:{row_carry (level n) m i}+{~row_carry (level n) m i}) by (unfold lin3yb1_kind.row_carry;dec).
 destruct Dc as [Rc|Nc].
 - apply lin3yb7_w_xz0_top.carry_all;[lia|exact Rc|intro E;apply NG;right;left;exact E].
 - apply lin3yb7_w_xz0_flag.lawV;[exact K9|exact I| |exact Gn|exact Lt]. intros [G|[G|(G & _)]];[apply NG;left;exact G|apply NG;right;left;exact G|exact (Nc G)].
Qed.
Theorem tiedW k m i : lin3yb7_w_xz0_deep.carryV k m i=true -> lin3yb1_date.lU k m (S i)=lin3yb1_date.lM k m (S i) -> lin3yb1_date.lU k m (S i)<32*k+1609 -> rowGapW k m i.
Proof. intros C E L. do 2 right. exact (conj (conj (lin3yb7_w_xz0_flag.flagV k m i C) E) L). Qed.
Theorem goneW k m i : lin3yb7_w_xz0_deep.carryV k m i=true -> lin3yb7_w_yb1_kind9.goneAt k m (S i) -> rowGapW k m (S i).
Proof.
 intros C G. destruct (lin3yb7_w_xz0_flag.goneV k m i C G) as [H|[H|(H & _)]];[left;exact H|right;left;exact H|exfalso].
 destruct G as ((_ & A & _) & _). destruct H as (_ & B & _). lia.
Qed.
Definition ownGap12 (k:nat) : Prop := let m:=rootM k in
 (GAP_rest k m \/ GAP_two_gone9 k m) \/ GAP_edge k m \/ GAP_carry_low k m \/ GAP_two_tie k m \/ ROWGAP_date k m.
Definition rowsGapL12 (k:nat) : Prop := lin3yb7_w_yb1_lineR.endsAt k /\ ownGap12 k.
Theorem list12 k : lin3yb7_w_yb1_lineR.gapList rowGapW k -> ownGap12 k.
Proof.
 unfold ownGap12,lin3yb7_w_yb1_lineR.gapList. cbv zeta. intros [(i & I & [G|[G|G]])|[G|[G|G]]];
 [left;left;exists i|right;left;exists i|do 2 right;left;exists i|left;right|do 3 right;left|do 4 right];first [exact (conj I G)|exact G].
Qed.
Theorem own12_in k : ownGap12 k -> lin3yb7_w_yb1_line11.ownGap11 k.
Proof.
 unfold ownGap12,lin3yb7_w_yb1_line11.ownGap11. cbv zeta. intros [G|[G|[(i & I & (C & _))|G]]];[left;exact G|right;left;exact G|do 2 right;left;exists i;exact (conj I C)|do 3 right;exact G].
Qed.
Theorem gap12_in k : rowsGapL12 k -> lin3yb7_w_yb1_line11.rowsGapL11 k.
Proof. intros (E & G). exact (conj E (own12_in k G)). Qed.
Definition own12_dec k : {ownGap12 k}+{~ownGap12 k}.
Proof.
 apply dec_or;[apply dec_or;[apply lin3yb7_w_xy2_line.restG_dec|]|].
 - apply dec_and.
   + unfold lin3yb7_w_yb1_edge5.edge3. apply dec_and;[apply Nat.eq_dec|apply dec_and;[destruct (lin3yb1_root.pays_dec k) as [P|P];[right;tauto|left;exact P]|apply Z_le_dec]].
   + unfold lin3yb7_w_xy2_kind.twoGone,lin3yb1_kind.row_miss. repeat first [apply dec_and|apply lt_dec|apply Nat.eq_dec|apply Z_lt_dec|apply Z_le_dec].
 - unfold GAP_edge,GAP_carry_low,GAP_two_tie,ROWGAP_date,lin3yb1_date.GAP_low_cut,lin3yb1_date.topDatesL,carry_low,lin3yb7_w_yb1_ckind.carry_tied,lin3yb1_kind.row_edge,lin3yb1_kind.row_carry. cbv zeta. dec.
Defined.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem off12 : 9<=k -> k mod 4=1 -> ~ownGap12 k -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 NG. exact (lin3yb7_w_yb1_lineT.offT rowGapW lin3yb7_w_xz0_deep.carryV lawW lin3yb7_w_xz0_flag.flagV tiedW goneW N K9 K41 (fun G=>NG (list12 k G))).
Qed.
Lemma offs12 : 9<=k -> k mod 4=1 -> lin3yb7_w_yb1_lineT.rowsGood N \/ ownGap12 k.
Proof. intros K9 K41. destruct (own12_dec k) as [G|NG];[right;exact G|left;exact (off12 K9 K41 NG)]. Qed.
End Off.
(* THE LINE LEVEL *)
Theorem line_rests12 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests rowsGapL12 k.
Proof. exact (lin3yb7_w_yb1_lineT.line_restsT ownGap12 offs12 k). Qed.
Theorem line_level12 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ rowsGapL12 k.
Proof. exact (lin3yb7_w_yb1_lineT.line_levelT ownGap12 offs12 k). Qed.
Theorem line_free12 k : 9<=k -> k mod 4=1 -> ~ownGap12 k -> lin3ex1_levels.stepAt k.
Proof. intros K9 K41 NG. destruct (line_level12 k K9 K41) as [S|(_ & G)];[exact S|contradiction]. Qed.
