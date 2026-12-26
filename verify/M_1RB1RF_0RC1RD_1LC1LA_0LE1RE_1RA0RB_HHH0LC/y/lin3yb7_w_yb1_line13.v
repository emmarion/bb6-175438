(* lin3yb7_w_yb1_line13 (stage lin3yb1), written by work/lin3yb1/gen_line13.py from lin3yb7_w_yb1_line12: THE LINE LEVEL WITH THE FACTS OF lin3xy9.  k = 1 mod 4, k >= 9, m = rootM k.
   ownGap13 k : an unpaid missed row over 10.66 X, or in the strips below 8.67 X, or below a carrying row with marker 0 spent (GAP_rest13);  row two visited once more (GAP_two_gone9);
     an unpaid row ONE date before its deadline, i >= 3, k <= 2i+5 (lin3xy9_far.GAP_near);  a carrying row under a tied one dated below 32k+1609 (GAP_carry_low);  an untied row dated below 32k+1609 (GAP_low_cut).
   Gone from ownGap12: GAP_two_tie (two_far), the top dates (date_only), a row two dates before its deadline (two_lawV): GAP_edge and the date clause of GAP_rest are GAP_near.
   line_level13 : stepAt k, or rowsGapL13 k (a stop of the line with ownGap13).   line_free13 : ~ownGap13 k -> stepAt k.   line_rests13 : for the rung.   own13_in : ownGap13 lies in ownGap12.   own13_dec : decidable.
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
From L3 Require lin3yb7_w_yb1_line12 lin3xy9_top lin3xy9_far lin3yb7_w_xy9_edge lin3yb7_w_xy9_plug.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation carry_low := lin3yb7_w_yb1_line12.carry_low.
Local Notation GAP_carry_low := lin3yb7_w_yb1_line12.GAP_carry_low.
Local Notation GAP_low_cut := lin3yb1_date.GAP_low_cut.
Local Notation GAP_near := lin3xy9_far.GAP_near.
Local Notation restAt := lin3yb7_w_xy9_edge.restAt.
Local Notation belowGone := lin3yb7_w_xy9_plug.belowGone.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Definition rowGapZ (k m i:nat) : Prop := restAt k m i \/ belowGone k m i \/ lin3yb7_w_xy9_plug.nearGap k m i \/ lin3yb7_w_xy9_plug.twoNear k m i \/ carry_low k m i.
Definition GAP_rest13 (k m:nat) : Prop := exists i,i+5<=k /\ (restAt k m i \/ belowGone k m i).
Definition ownGap13 (k:nat) : Prop := let m:=rootM k in (GAP_rest13 k m \/ GAP_two_gone9 k m) \/ GAP_near k m \/ GAP_carry_low k m \/ GAP_low_cut k m.
Definition rowsGapL13 (k:nat) : Prop := lin3yb7_w_yb1_lineR.endsAt k /\ ownGap13 k.
Lemma near_under k m i : (lin3yb1_date.lP k i (lU k m i)<=AP (lin3yb1_date.lSz k i))%Z -> 7<=k -> S (lU k m i)=lM k m i -> lin3yb7_w_xy9_plug.nearGap k m i.
Proof. intros C K E. split;[exact E|]. pose proof (lin3xy9_far.ap_toll k i ltac:(lia)). lia. Qed.
Theorem lawZ n m b i : 9<=level n -> i+5<=level n -> ~rowGapZ (level n) m i -> (b=true -> ~lin3yb7_w_yb1_kind9.goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xz0_deep.carryV (level n) m i) i.
Proof.
 intros K9 I NG Gn Lt. assert (K7:7<=level n) by lia.
 assert (Dc:{row_carry (level n) m i}+{~row_carry (level n) m i}) by (unfold lin3yb1_kind.row_carry;dec).
 destruct Dc as [Rc|Nc].
 - pose proof Rc as (_ & Cap & _). destruct (le_lt_dec (lM (level n) m i) (lU (level n) m i+2)) as [E|E].
   + destruct (Nat.eq_dec (S (lU (level n) m i)) (lM (level n) m i)) as [E1|E1];[exfalso;apply NG;do 2 right;left;exact (near_under _ _ _ Cap K7 E1)|].
     destruct (Nat.eq_dec i 0) as [I0|I0].
     * exfalso. apply NG. do 3 right. left. split;[exact I0|]. split;[exact (conj Lt E)|]. pose proof (lin3xy9_far.ap_toll (level n) i ltac:(lia)). lia.
     * apply lin3yb7_w_xy9_plug.carry_all2;[exact K7|exact Rc|lia|lia].
   + apply lin3yb7_w_xz0_top.carry_all;[exact K7|exact Rc|]. intros (_ & _ & G). lia.
 - apply lin3yb7_w_xy9_plug.lawY;[exact K9|exact I| |exact Gn|exact Lt]. intros [G|[G|[G|[G|(G & _)]]]];
   [apply NG;left;exact G|apply NG;right;left;exact G|apply NG;do 2 right;left;exact G|apply NG;do 3 right;left;exact G|exact (Nc G)].
Qed.
Theorem tiedZ k m i : lin3yb7_w_xz0_deep.carryV k m i=true -> lU k m (S i)=lM k m (S i) -> lU k m (S i)<32*k+1609 -> rowGapZ k m i.
Proof. intros C E L. do 4 right. exact (conj (conj (lin3yb7_w_xz0_flag.flagV k m i C) E) L). Qed.
Theorem goneZ k m i : lin3yb7_w_xz0_deep.carryV k m i=true -> lin3yb7_w_yb1_kind9.goneAt k m (S i) -> rowGapZ k m (S i).
Proof.
 intros C G. destruct (lin3yb7_w_xy9_plug.goneY k m i C G) as [H|[H|[H|[H|(H & _)]]]];[left;exact H|right;left;exact H|do 2 right;left;exact H|do 3 right;left;exact H|exfalso].
 destruct G as ((_ & A & _) & _). destruct H as (_ & B & _). lia.
Qed.
Theorem list13 k : 9<=k -> lin3yb7_w_yb1_lineR.gapList rowGapZ k -> ownGap13 k.
Proof.
 intros K9. unfold ownGap13,lin3yb7_w_yb1_lineR.gapList. cbv zeta. intros [(i & I & G)|[G|[G|G]]].
 - destruct G as [G|[G|[G|[G|G]]]].
   + left. left. exists i. exact (conj I (or_introl G)).
   + left. left. exists i. exact (conj I (or_intror G)).
   + right. left. destruct G as (E & P). destruct (lin3xy9_far.near_rows k i K9 I E P) as (A & B). apply (lin3xy9_far.near_in k (rootM k) i I).
     exact (conj A (conj B (conj (conj E P) (lin3xy9_far.near_bound k i K9 I E P)))).
   + exfalso. destruct G as (-> & G & _). pose proof (lin3xy9_far.two_far k K9). lia.
   + do 2 right. left. exists i. exact (conj I G).
 - left. right. exact G.
 - exfalso. unfold GAP_two_tie in G. pose proof (lin3xy9_far.two_far k K9) as T. change (lM k (rootM k) 0) with (S (rootM k)) in T. lia.
 - do 3 right. exact (lin3xy9_top.date_only k K9 G).
Qed.
Theorem own13_in k : ownGap13 k -> lin3yb7_w_yb1_line12.ownGap12 k.
Proof.
 unfold ownGap13,lin3yb7_w_yb1_line12.ownGap12. cbv zeta. intros [[(i & I & [G|(B & G)])|G]|[(i & I3 & I & Kl & (E & P) & _)|[G|G]]].
 - left. left. exists i. exact (conj I (lin3yb7_w_xy9_edge.rest_in _ _ _ G)).
 - left. left. exists i. split;[exact I|]. destruct G as (Ms & Ev & Pr & Sp). split;[exact Ms|]. right. right. split;[exact Ev|]. split;[exact Pr|]. right. exact (conj B Sp).
 - left. right. exact G.
 - destruct (Z_le_gt_dec (lin3yb1_date.lP k i (lU k (rootM k) i)) (AP (lin3yb1_date.lSz k i))) as [C|C].
   + right. left. exists i. split;[exact I|]. split;[lia|]. split;[exact C|lia].
   + left. left. exists i. split;[exact I|]. split;[|left;lia]. split;[lia|]. split;[lia|exact P].
 - do 2 right. left. exact G.
 - do 4 right. left. exact G.
Qed.
Theorem gap13_in k : rowsGapL13 k -> lin3yb7_w_yb1_line12.rowsGapL12 k.
Proof. intros (E & G). exact (conj E (own13_in k G)). Qed.
Lemma ex_dec (A:nat->Prop) k : (forall i,{A i}+{~A i}) -> {exists i,i+5<=k /\ A i}+{~exists i,i+5<=k /\ A i}.
Proof.
 intro Da. assert (H:forall a,{exists i,i<a /\ i+5<=k /\ A i}+{~exists i,i<a /\ i+5<=k /\ A i}).
 { induction a as [|a IH];[right;intros (i & L & _);lia|]. destruct IH as [Y|N];[left;destruct Y as (i & L & E);exists i;split;[lia|exact E]|].
   destruct (le_dec (a+5) k) as [L|L];[destruct (Da a) as [G|G];[left;exists a;split;[lia|exact (conj L G)]|]|];right;intros (i & Li & I5 & G');(destruct (Nat.eq_dec i a) as [->|Ne];[contradiction|apply N;exists i;split;[lia|exact (conj I5 G')]]). }
 destruct (H k) as [Y|N];[left;destruct Y as (i & _ & E);exists i;exact E|right;intros (i & I5 & G);apply N;exists i;split;[lia|exact (conj I5 G)]].
Defined.
Definition own13_dec k : {ownGap13 k}+{~ownGap13 k}.
Proof.
 assert (Dn:{exists i,i+5<=k /\ lin3xy9_far.nearAt k (rootM k) i}+{~exists i,i+5<=k /\ lin3xy9_far.nearAt k (rootM k) i})
  by (apply ex_dec;intro i;unfold lin3xy9_far.nearAt,lin3xy9_far.nearRow;repeat first [apply dec_and|apply le_dec|apply Nat.eq_dec|apply Z_lt_dec]).
 apply dec_or;[apply dec_or|apply dec_or].
 - apply ex_dec. intro i. unfold lin3yb7_w_xy9_edge.restAt,lin3yb7_w_xy9_plug.belowGone,lin3yb7_w_yb1_kind9.goneAt,lin3yb7_w_xy2_kind.rest_strip,lin3yb1_kind.row_miss,lin3xw4_row.underLimit. cbv zeta.
   repeat first [apply dec_and|apply dec_or|apply lin3yb7_w_xy2_line.fall_dec|apply lin3yb7_w_xy2_line.below_dec|apply lt_dec|apply le_dec|apply Nat.eq_dec|apply Z_lt_dec|apply Z_le_dec|apply dec_not].
 - apply dec_and.
   + unfold lin3yb7_w_yb1_edge5.edge3. apply dec_and;[apply Nat.eq_dec|apply dec_and;[destruct (lin3yb1_root.pays_dec k) as [P|P];[right;tauto|left;exact P]|apply Z_le_dec]].
   + unfold lin3yb7_w_xy2_kind.twoGone,lin3yb1_kind.row_miss. repeat first [apply dec_and|apply lt_dec|apply Nat.eq_dec|apply Z_lt_dec|apply Z_le_dec].
 - destruct Dn as [Y|N];[left;destruct Y as (i & I & A & G);exists i;exact (conj A (conj I G))|right;intros (i & A & I & G);apply N;exists i;exact (conj I (conj A G))].
 - unfold lin3yb7_w_yb1_line12.GAP_carry_low,lin3yb1_date.GAP_low_cut,lin3yb7_w_yb1_line12.carry_low,lin3yb7_w_yb1_ckind.carry_tied,lin3yb1_kind.row_carry. dec.
Defined.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem off13 : 9<=k -> k mod 4=1 -> ~ownGap13 k -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 NG. exact (lin3yb7_w_yb1_lineT.offT rowGapZ lin3yb7_w_xz0_deep.carryV lawZ lin3yb7_w_xz0_flag.flagV tiedZ goneZ N K9 K41 (fun G=>NG (list13 k K9 G))).
Qed.
Lemma offs13 : 9<=k -> k mod 4=1 -> lin3yb7_w_yb1_lineT.rowsGood N \/ ownGap13 k.
Proof. intros K9 K41. destruct (own13_dec k) as [G|NG];[right;exact G|left;exact (off13 K9 K41 NG)]. Qed.
End Off.
(* THE LINE LEVEL *)
Theorem line_rests13 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests rowsGapL13 k.
Proof. exact (lin3yb7_w_yb1_lineT.line_restsT ownGap13 offs13 k). Qed.
Theorem line_level13 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ rowsGapL13 k.
Proof. exact (lin3yb7_w_yb1_lineT.line_levelT ownGap13 offs13 k). Qed.
Theorem line_free13 k : 9<=k -> k mod 4=1 -> ~ownGap13 k -> lin3ex1_levels.stepAt k.
Proof. intros K9 K41 NG. destruct (line_level13 k K9 K41) as [S|(_ & G)];[exact S|contradiction]. Qed.
