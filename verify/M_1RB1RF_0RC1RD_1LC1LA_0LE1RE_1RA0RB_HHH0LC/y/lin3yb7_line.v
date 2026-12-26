(* lin3yb7_line (stage lin3yb7), after lin3yb7_w_yb1_line14: THE LINE LEVEL WITHOUT THE LOW CUT.  k = 1 mod 4, k >= 9, m = rootM k.
   ownGapD k : lin3xy9_far.GAP_near k (rootM k) alone: an unpaid row ONE date before its deadline, i >= 3, k <= 2i+5.
   Gone from lin3yb7_w_yb1_line14.ownGap14: GAP_low_cut (an untied row dated below 32k+1609; it was a bound of the proofs: the row laws take lin3yb7_ready.dateOK, true for every row)
     and GAP_carry_low (a carrying row under a tied row dated below 32k+1609; that row is listed now, lin3yb7_date.cut_above).
   lawD : off rowGapD every row that is not tied has its law.   line_levelD : stepAt k, or a stop of the line with ownGapD.   line_freeD : ~ownGapD k -> stepAt k.   line_restsD : for the rung.   ownD_in : ownGapD lies in ownGap14.   ownD_dec : decidable.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e227_upper lin3xw5_use lin3ex1_levels lin3yb1_date lin3yb1_own lin3yb1_kind lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kindT lin3yb7_w_yb1_lineR lin3yb7_w_yb1_lineT lin3yb7_w_yb1_line13 lin3yb7_w_yb1_line14 lin3xy9_far lin3yb7_w_xy9_plug lin3yb7_w_xz0_deep lin3yb7_w_xz0_flag lin3yb7_w_xz0_top lin3yb7_w_xz7_flag lin3yb7_w_xz7_high.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3e41_tow lin3e221_loop lin3ex6u_base.
From L3 Require Import lin3yb1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation GAP_near := lin3xy9_far.GAP_near.
Definition rowGapD (k m i:nat) : Prop := lin3yb7_w_xy9_plug.nearGap k m i \/ lin3yb7_w_xy9_plug.twoNear k m i \/ ~lin3yb7_w_xz7_high.topAt k m.
Theorem lawD n m b i : 9<=level n -> i+5<=level n -> ~rowGapD (level n) m i -> lU (level n) m i<lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xz0_deep.carryV (level n) m i) i.
Proof.
 intros K9 I NG Lt. assert (K7:7<=level n) by lia.
 assert (Dc:{lin3yb1_kind.row_carry (level n) m i}+{~lin3yb1_kind.row_carry (level n) m i}) by (unfold lin3yb1_kind.row_carry;dec).
 destruct Dc as [Rc|Nc].
 - pose proof Rc as (_ & Cap & _). destruct (le_lt_dec (lM (level n) m i) (lU (level n) m i+2)) as [E|E].
   + destruct (Nat.eq_dec (S (lU (level n) m i)) (lM (level n) m i)) as [E1|E1];[exfalso;apply NG;left;exact (lin3yb7_w_yb1_line13.near_under _ _ _ Cap K7 E1)|].
     destruct (Nat.eq_dec i 0) as [I0|I0].
     * exfalso. apply NG. right. left. split;[exact I0|]. split;[exact (conj Lt E)|]. pose proof (lin3xy9_far.ap_toll (level n) i ltac:(lia)). lia.
     * apply lin3yb7_w_xy9_plug.carry_all2;[exact K7|exact Rc|lia|lia].
   + apply lin3yb7_w_xz0_top.carry_all;[exact K7|exact Rc|]. intros (_ & _ & G). lia.
 - apply lin3yb7_w_xz7_flag.lawW;[exact K9|exact I| |exact Lt]. intros [G|[G|[(G & _)|G]]];[apply NG;left;exact G|apply NG;right;left;exact G|exact (Nc G)|apply NG;do 2 right;exact G].
Qed.
Definition ownGapD (k:nat) : Prop := GAP_near k (rootM k).
Definition rowsGapLD (k:nat) : Prop := lin3yb7_w_yb1_lineR.endsAt k /\ ownGapD k.
Theorem listD k i : 9<=k -> i+5<=k -> rowGapD k (rootM k) i -> ownGapD k.
Proof.
 intros K9 I [(E & P)|[(E & G & _)|G]].
 - destruct (lin3xy9_far.near_rows k i K9 I E P) as (A & B). apply (lin3xy9_far.near_in k (rootM k) i I).
   exact (conj A (conj B (conj (conj E P) (lin3xy9_far.near_bound k i K9 I E P)))).
 - exfalso. subst i. pose proof (lin3xy9_far.two_far k K9). lia.
 - exfalso. exact (G (lin3yb7_w_xz7_high.top_root k K9)).
Qed.
Theorem ownD_in k : ownGapD k -> lin3yb7_w_yb1_line14.ownGap14 k.
Proof. intro G. left. exact G. Qed.
Theorem gapD_in k : rowsGapLD k -> lin3yb7_w_yb1_line14.rowsGapL14 k.
Proof. intros (E & G). exact (conj E (ownD_in k G)). Qed.
Definition ownD_dec k : {ownGapD k}+{~ownGapD k}.
Proof.
 assert (Dn:{exists i,i+5<=k /\ lin3xy9_far.nearAt k (rootM k) i}+{~exists i,i+5<=k /\ lin3xy9_far.nearAt k (rootM k) i})
  by (apply lin3yb7_w_yb1_line13.ex_dec;intro i;unfold lin3xy9_far.nearAt,lin3xy9_far.nearRow;repeat first [apply dec_and|apply le_dec|apply Nat.eq_dec|apply Z_lt_dec]).
 destruct Dn as [Y|N];[left;destruct Y as (i & I & A & G);exists i;exact (conj A (conj I G))|right;intros (i & A & I & G);apply N;exists i;exact (conj I (conj A G))].
Defined.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem offD : 9<=k -> k mod 4=1 -> ~ownGapD k -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 NG. apply (lin3yb7_w_yb1_line14.offGN rowGapD lin3yb7_w_xz0_deep.carryV (fun n m b i A B C E=>lin3yb7_w_yb1_kindT.law_front n m b _ i (lawD n m b i A B C E)) lin3yb7_w_xz0_flag.flagV N K9 K41).
 intros i I G. exact (NG (listD k i K9 I G)).
Qed.
Lemma offsD : 9<=k -> k mod 4=1 -> lin3yb7_w_yb1_lineT.rowsGood N \/ ownGapD k.
Proof. intros K9 K41. destruct (ownD_dec k) as [G|NG];[right;exact G|left;exact (offD K9 K41 NG)]. Qed.
End Off.
(* THE LINE LEVEL *)
Theorem line_restsD k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests rowsGapLD k.
Proof. exact (lin3yb7_w_yb1_lineT.line_restsT ownGapD offsD k). Qed.
Theorem line_levelD k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ rowsGapLD k.
Proof. exact (lin3yb7_w_yb1_lineT.line_levelT ownGapD offsD k). Qed.
Theorem line_freeD k : 9<=k -> k mod 4=1 -> ~ownGapD k -> lin3ex1_levels.stepAt k.
Proof. intros K9 K41 NG. destruct (line_levelD k K9 K41) as [S|(_ & G)];[exact S|contradiction]. Qed.
