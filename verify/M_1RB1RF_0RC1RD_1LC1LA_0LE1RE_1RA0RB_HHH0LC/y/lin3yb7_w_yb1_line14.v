(* lin3yb7_w_yb1_line14 (stage lin3yb1), written by work/lin3yb1/gen_line14.py: THE LINE LEVEL WITH THE ROW LAWS OF lin3xz7.  k = 1 mod 4, k >= 9, m = rootM k.
   ownGap14 k : an unpaid row ONE date before its deadline, i >= 3, k <= 2i+5 (lin3xy9_far.GAP_near);  a carrying row under a tied one dated below 32k+1609 (GAP_carry_low);  an untied row dated below 32k+1609 (GAP_low_cut).
   Gone from ownGap13: GAP_rest13 (every other missed row has its law) and GAP_two_gone9 (the law holds for a row visited once more with marker 0 spent too).
   offGN        : offG without TiedG and without ~GAP_low_cut.
   offG         : THE ONE FORM of offT for laws that ask nothing of a spent marker 0: a row gap RG and a flag fl with LawG (lin3yb7_w_yb1_kindT.rowLawN: the exit front may depend on the entry front and on whether the row is visited once more), FlagG, TiedG; the dates of the line are used (lin3xy9_top.top_line, lin3xy9_far.two_far), so only RG and GAP_low_cut are left.
   line_level14 : stepAt k, or rowsGapL14 k (a stop of the line with ownGap14).   line_free14 : ~ownGap14 k -> stepAt k.   line_rests14 : for the rung.   own14_in : ownGap14 lies in ownGap13.   own14_dec : decidable.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb7_date.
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
From L3 Require lin3yb7_w_yb1_line13 lin3yb7_w_xz7_high lin3yb7_w_xz7_flag lin3xz5_up.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
(* THE ROWS FROM ROW LAWS *)
Section Gaps.
Variable RG : nat->nat->nat->Prop.
Variable fl : nat->nat->nat->bool.
Hypothesis LawG : forall n m b i,9<=level n -> i+5<=level n -> ~RG (level n) m i -> lU (level n) m i<lM (level n) m i -> lin3yb7_w_yb1_kindT.rowLawN n m b (fl (level n) m i) i.
Hypothesis FlagG : forall k m i,fl k m i=true -> lin3yb1_kind.row_carry k m i.
Hypothesis TiedG : forall k m i,fl k m i=true -> lU k m (S i)=lM k m (S i) -> lU k m (S i)<32*k+1609 -> RG k m i.
Variable N : nat.
Local Notation k := (level N).
Theorem offGN : 9<=k -> k mod 4=1 -> (forall i,i+5<=k -> ~RG k (rootM k) i) -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 Ro. set (m:=rootM k) in *. pose proof (lin3xy9_top.top_line k K9 : lin3yb1_date.topDatesL k m) as Tp.
 assert (NT:lU k m 0<m) by (pose proof (lin3xy9_far.two_far k K9) as T;change (lM k (rootM k) 0) with (S m) in T;fold m in T;lia).
 destruct (lin3yb7_date.cut_index_free k m K9 Tp) as (c & CM & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. fold m in Ec.
 assert (Lim:forall q,q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 apply (lin3yb7_w_yb1_lineT.good_of N K9 K41 (conj Tp NT) (fl k m)).
 - intros i I Lt. apply LawG;[exact K9|exact I|exact (Ro i I)|exact Lt].
 - intros i I C. pose proof (FlagG _ _ _ C) as (Lt & Cap & Sl). fold m. pose proof (lin3yb1_date.low49 k m K9 Tp i I) as L49.
   assert (I6:S i+5<=k).
   { destruct (Nat.eq_dec i (k-5)) as [E|N0];[exfalso|lia]. pose proof Tp as (_ & _ & _ & _ & E5 & M5). rewrite E in Lt. lia. }
   unfold lin3yb7_w_yb1_kindT.carryT. cbv zeta. split;[exact I6|]. split;[exact Lt|].
   split;[exact (lin3yb7_w_xz0_carry.mark_row N m c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM i ltac:(lia) Sl Cap)|].
   intro E. exact (lin3xz5_up.tie_pays k m i ltac:(lia) L49 (lin3yb7_w_yb1_lineT.slot_four (lU k m i) ltac:(lia) Sl) Lt E).
 - intro E3. apply LawG;[exact K9|lia|exact (Ro 0 ltac:(lia))|exact (Nat.lt_lt_succ_r _ _ NT)].
Qed.
Theorem offG : 9<=k -> k mod 4=1 -> (forall i,i+5<=k -> ~RG k (rootM k) i) -> ~GAP_low_cut k (rootM k) -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof using LawG FlagG TiedG. intros K9 K41 Ro _. exact (offGN K9 K41 Ro). Qed.
End Gaps.
(* THE ROW GAPS THAT STAY *)
Definition rowGapN (k m i:nat) : Prop := lin3yb7_w_xy9_plug.nearGap k m i \/ lin3yb7_w_xy9_plug.twoNear k m i \/ ~lin3yb7_w_xz7_high.topAt k m \/ carry_low k m i.
Theorem lawN n m b i : 9<=level n -> i+5<=level n -> ~rowGapN (level n) m i -> lU (level n) m i<lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xz0_deep.carryV (level n) m i) i.
Proof.
 intros K9 I NG Lt.
 assert (Dc:{lin3yb1_kind.row_carry (level n) m i}+{~lin3yb1_kind.row_carry (level n) m i}) by (unfold lin3yb1_kind.row_carry;dec).
 destruct Dc as [Rc|Nc].
 - pose proof Rc as (_ & Cap & _). assert (Nm:~lin3yb1_kind.row_miss (level n) m i) by (intros (_ & A & _);lia).
   apply lin3yb7_w_yb1_line13.lawZ;[exact K9|exact I| |intros _ (A & _);exact (Nm A)|exact Lt].
   intros [(A & _)|[(_ & (A & _))|[G|[G|G]]]];[exact (Nm A)|exact (Nm A)|apply NG;left;exact G|apply NG;right;left;exact G|apply NG;do 3 right;exact G].
 - apply lin3yb7_w_xz7_flag.lawW;[exact K9|exact I| |exact Lt]. intros [G|[G|[(G & _)|G]]];[apply NG;left;exact G|apply NG;right;left;exact G|exact (Nc G)|apply NG;do 2 right;left;exact G].
Qed.
Theorem tiedN k m i : lin3yb7_w_xz0_deep.carryV k m i=true -> lU k m (S i)=lM k m (S i) -> lU k m (S i)<32*k+1609 -> rowGapN k m i.
Proof. intros C E L. do 3 right. exact (conj (conj (lin3yb7_w_xz0_flag.flagV k m i C) E) L). Qed.
Definition ownGap14 (k:nat) : Prop := let m:=rootM k in GAP_near k m \/ GAP_carry_low k m \/ GAP_low_cut k m.
Definition rowsGapL14 (k:nat) : Prop := lin3yb7_w_yb1_lineR.endsAt k /\ ownGap14 k.
Theorem list14 k i : 9<=k -> i+5<=k -> rowGapN k (rootM k) i -> ownGap14 k.
Proof.
 intros K9 I [(E & P)|[(E & G & _)|[G|G]]].
 - left. destruct (lin3xy9_far.near_rows k i K9 I E P) as (A & B). apply (lin3xy9_far.near_in k (rootM k) i I).
   exact (conj A (conj B (conj (conj E P) (lin3xy9_far.near_bound k i K9 I E P)))).
 - exfalso. subst i. pose proof (lin3xy9_far.two_far k K9). lia.
 - exfalso. exact (G (lin3yb7_w_xz7_high.top_root k K9)).
 - right. left. exists i. exact (conj I G).
Qed.
Theorem own14_in k : ownGap14 k -> lin3yb7_w_yb1_line13.ownGap13 k.
Proof. unfold ownGap14,lin3yb7_w_yb1_line13.ownGap13. cbv zeta. intro G. right. exact G. Qed.
Theorem gap14_in k : rowsGapL14 k -> lin3yb7_w_yb1_line13.rowsGapL13 k.
Proof. intros (E & G). exact (conj E (own14_in k G)). Qed.
Definition own14_dec k : {ownGap14 k}+{~ownGap14 k}.
Proof.
 assert (Dn:{exists i,i+5<=k /\ lin3xy9_far.nearAt k (rootM k) i}+{~exists i,i+5<=k /\ lin3xy9_far.nearAt k (rootM k) i})
  by (apply lin3yb7_w_yb1_line13.ex_dec;intro i;unfold lin3xy9_far.nearAt,lin3xy9_far.nearRow;repeat first [apply dec_and|apply le_dec|apply Nat.eq_dec|apply Z_lt_dec]).
 apply dec_or.
 - destruct Dn as [Y|N];[left;destruct Y as (i & I & A & G);exists i;exact (conj A (conj I G))|right;intros (i & A & I & G);apply N;exists i;exact (conj I (conj A G))].
 - unfold lin3yb7_w_yb1_line12.GAP_carry_low,lin3yb1_date.GAP_low_cut,lin3yb7_w_yb1_line12.carry_low,lin3yb7_w_yb1_ckind.carry_tied,lin3yb1_kind.row_carry. dec.
Defined.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem off14 : 9<=k -> k mod 4=1 -> ~ownGap14 k -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 NG. apply (offG rowGapN lin3yb7_w_xz0_deep.carryV (fun n m b i A B C E=>lin3yb7_w_yb1_kindT.law_front n m b _ i (lawN n m b i A B C E)) lin3yb7_w_xz0_flag.flagV tiedN N K9 K41).
 - intros i I G. exact (NG (list14 k i K9 I G)).
 - intro L. apply NG. do 2 right. exact L.
Qed.
Lemma offs14 : 9<=k -> k mod 4=1 -> lin3yb7_w_yb1_lineT.rowsGood N \/ ownGap14 k.
Proof. intros K9 K41. destruct (own14_dec k) as [G|NG];[right;exact G|left;exact (off14 K9 K41 NG)]. Qed.
End Off.
(* THE LINE LEVEL *)
Theorem line_rests14 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests rowsGapL14 k.
Proof. exact (lin3yb7_w_yb1_lineT.line_restsT ownGap14 offs14 k). Qed.
Theorem line_level14 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ rowsGapL14 k.
Proof. exact (lin3yb7_w_yb1_lineT.line_levelT ownGap14 offs14 k). Qed.
Theorem line_free14 k : 9<=k -> k mod 4=1 -> ~ownGap14 k -> lin3ex1_levels.stepAt k.
Proof. intros K9 K41 NG. destruct (line_level14 k K9 K41) as [S|(_ & G)];[exact S|contradiction]. Qed.
