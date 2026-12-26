(* lin3yb1_cover (stage lin3yb1, by hand): THE LINE'S ROWS COVER.  k = level n, m = the root's last call, CR, QE the root's first and last visit (as lin3ya7_rest.rowsGiven).
   line_rows_cover : rowsGiven n m CR QE, or a named gap LROWGAP n m CR QE; premises only those of lin3ya7_rest.tableGiven (9 <= k, openReady, root limit and room to 4m+11, CR < S QE).
   tab_line / given_line : the cover as a table for lin3ya7_rest (true off the gaps), so that lin3ya7_rest.pass_rest, late_rest, gone_rest give a MACHINE STEP:
   core_or, pass_or, late_or, gone_or : stepFrom N, or the gap at that ending's CR and QE.
   The gaps (each in the level's integers, lin3yb1_kind / lin3yb1_date):
     GAP_miss, GAP_edge, GAP_spent_high, GAP_two_tie, ROWGAP_date : lin3xv6's names, for the line's dates;
     GAP_carry_line (unpaid at a date 0 mod 4: no line law), GAP_spent_mid (date 2 mod 4 from row four on between the 112 and 352 edges),
     GAP_corner (the rectangle's price one date before an odd date, at marker 5+2h), GAP_grow (the growth sum of the rows over 8 T). *)
From L3 Require lin3yb1_date lin3yb1_kind lin3ya7_rest lin3ya0_width lin3xe1_wire lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e9_unit lin3e772_index lin3e304_many lin3e565_tail lin3ex6u_y01h_rows.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3y01h_cap lin3ex6u_base lin3xg2_level lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_step lin3ya7_roots lin3ya7_rest.
From L3 Require Import lin3ex6u_y01h_free.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.

(* THE GAPS *)
Definition GAP_miss (k m:nat) : Prop := exists i,i+5<=k /\ lin3yb1_kind.row_miss k m i.
Definition GAP_edge (k m:nat) : Prop := exists i,i+5<=k /\ lin3yb1_kind.row_edge k m i.
Definition GAP_carry_line (k m:nat) : Prop := exists i,i+5<=k /\ lin3yb1_kind.row_carry k m i.
Definition GAP_spent_high (k m:nat) : Prop := exists i,i+5<=k /\ lin3yb1_kind.row_high2 k m i.
Definition GAP_spent_mid (k m:nat) : Prop := exists i,i+5<=k /\ lin3yb1_kind.row_mid2 k m i.
Definition GAP_corner (k m:nat) : Prop := exists i,i+5<=k /\ lin3yb1_kind.row_corner k m i.
Definition GAP_two_tie (k m:nat) : Prop := m<=lin3yb1_date.lU k m 0.
Definition GAP_grow (k m CR QE:nat) : Prop := ~growthZ (Z.of_nat (P0K k)) (k-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m)))
 (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j)).
Definition ROWGAP_date (k m:nat) : Prop := lin3yb1_date.GAP_low_cut k m \/ ~lin3yb1_date.topDatesL k m.
Definition LROWGAP (n m CR QE:nat) : Prop := let k:=level n in
 GAP_miss k m \/ GAP_edge k m \/ GAP_spent_high k m \/ GAP_carry_line k m \/ GAP_spent_mid k m \/ GAP_corner k m \/ GAP_two_tie k m \/ GAP_grow k m CR QE \/ ROWGAP_date k m.

(* every gap is decidable *)
Lemma dec_and A B : {A}+{~A} -> {B}+{~B} -> {A/\B}+{~(A/\B)}. Proof. intros [a|a] [b|b];[left;tauto|right;tauto|right;tauto|right;tauto]. Defined.
Lemma dec_or A B : {A}+{~A} -> {B}+{~B} -> {A\/B}+{~(A\/B)}. Proof. intros [a|a] [b|b];[left;tauto|left;tauto|left;tauto|right;tauto]. Defined.
Lemma dec_not A : {A}+{~A} -> {~A}+{~~A}. Proof. intros [a|a];[right;tauto|left;tauto]. Defined.
Lemma ex_dec (P:nat->Prop) (d:forall j,{P j}+{~P j}) a : {exists j,j<a /\ P j}+{~exists j,j<a /\ P j}.
Proof.
 induction a as [|a IH];[right;intros (j & J & _);lia|]. destruct IH as [H|H];[left;destruct H as (j & J & Pj);exists j;split;[lia|exact Pj]|].
 destruct (d a) as [Pa|Pa];[left;exists a;split;[lia|exact Pa]|right;intros (j & J & Pj);destruct (Nat.eq_dec j a) as [->|N];[exact (Pa Pj)|apply H;exists j;split;[lia|exact Pj]]].
Defined.
Lemma ex5_dec (P:nat->Prop) (d:forall j,{P j}+{~P j}) k : {exists j,j+5<=k /\ P j}+{~exists j,j+5<=k /\ P j}.
Proof.
 destruct (ex_dec P d (k-4)) as [H|H];[left|right].
 - destruct H as (j & J & Pj). exists j. split;[lia|exact Pj].
 - intros (j & J & Pj). apply H. exists j. split;[lia|exact Pj].
Defined.
Ltac dec := match goal with
 | |- {_ /\ _}+{_} => apply dec_and;dec
 | |- {_ \/ _}+{_} => apply dec_or;dec
 | |- {~ _}+{_} => apply dec_not;dec
 | |- {(_<_)%nat}+{_} => apply lt_dec
 | |- {(_<=_)%nat}+{_} => apply le_dec
 | |- {(_=_)%nat}+{_} => apply Nat.eq_dec
 | |- {(_<_)%Z}+{_} => apply Z_lt_dec
 | |- {(_<=_)%Z}+{_} => apply Z_le_dec
 | |- {exists j,j+5<=_ /\ _}+{_} => apply ex5_dec;intro;dec
 end.
Definition lrowgap_dec n m CR QE : {LROWGAP n m CR QE}+{~LROWGAP n m CR QE}.
Proof.
 unfold LROWGAP,GAP_miss,GAP_edge,GAP_spent_high,GAP_carry_line,GAP_spent_mid,GAP_corner,GAP_two_tie,GAP_grow,ROWGAP_date,lin3yb1_date.GAP_low_cut,lin3yb1_date.topDatesL,growthZ,
  lin3yb1_kind.row_miss,lin3yb1_kind.row_edge,lin3yb1_kind.row_carry,lin3yb1_kind.row_high2,lin3yb1_kind.row_mid2,lin3yb1_kind.row_corner. cbv zeta. dec.
Defined.

(* THE COVER *)
Theorem line_rows_cover n m CR QE : 9<=level n -> lin3ex6_open.openReady (level n) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) -> CR<S QE -> lin3ya7_rest.rowsGiven n m CR QE \/ LROWGAP n m CR QE.
Proof.
 intros K9 Lf Lim Room Late. set (k:=level n). unfold LROWGAP. cbv zeta. fold k.
 destruct (lt_dec (lin3yb1_date.lU k m 0) m) as [NT|T];[|right;do 6 right;left;unfold GAP_two_tie;lia].
 assert (Dd:{lin3yb1_date.topDatesL k m}+{~lin3yb1_date.topDatesL k m}) by (unfold lin3yb1_date.topDatesL;dec).
 destruct Dd as [Tp|Tp];[|right;do 8 right;right;exact Tp].
 assert (Ld:{lin3yb1_date.GAP_low_cut k m}+{~lin3yb1_date.GAP_low_cut k m}) by (unfold lin3yb1_date.GAP_low_cut;dec).
 destruct Ld as [L|NL];[right;do 8 right;left;exact L|].
 assert (Cd:{GAP_corner k m}+{~GAP_corner k m}) by (unfold GAP_corner,lin3yb1_kind.row_corner;dec).
 destruct Cd as [Co|NCo];[right;do 5 right;left;exact Co|].
 assert (Gd:{GAP_grow k m CR QE}+{~GAP_grow k m CR QE}) by (unfold GAP_grow,growthZ;dec).
 destruct Gd as [G|NG];[right;do 7 right;left;exact G|].
 assert (Gz:growthZ (Z.of_nat (P0K k)) (k-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m)))
  (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j))).
 { unfold GAP_grow,growthZ in NG. unfold growthZ. lia. }
 destruct (lin3yb1_date.cut_index k m K9 Tp NL) as (c & CM & Sz & Ti).
 assert (NC:forall i,i+5<=k -> ~lin3yb1_kind.row_corner k m i) by (intros i I C;apply NCo;exists i;split;assumption).
 destruct (lin3yb1_kind.rows_or n m c (conj K9 (le_n _)) Lf Lim Tp NT NC CM Sz Ti Room CR QE Late Gz) as [R|(i & I & G)];[left;exact R|right].
 destruct G as [G|[G|[G|[G|G]]]].
 - left. exists i. split;assumption.
 - right;left. exists i. split;assumption.
 - do 3 right;left. exists i. split;assumption.
 - do 2 right;left. exists i. split;assumption.
 - do 4 right;left. exists i. split;assumption.
Qed.

(* THE STEP: the cover as a table of lin3ya7_rest *)
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition tab_line (N:nat) (r:LineLevel) : bool := if lrowgap_dec N (Z.to_nat (lM r)) (Z.to_nat (startZ r)) (Z.to_nat (endZ r)) then false else true.
Theorem given_line : lin3ya7_rest.tableGiven tab_line.
Proof.
 intros N r m CR QE (K9 & _) V Lf Li Ro Lt Es Ee T. unfold tab_line in T.
 replace (Z.to_nat (lM r)) with m in T by lia. replace (Z.to_nat (startZ r)) with CR in T by lia. replace (Z.to_nat (endZ r)) with QE in T by lia.
 destruct (lrowgap_dec N m CR QE) as [G|G];[discriminate T|]. destruct (line_rows_cover N m CR QE K9 Lf Li Ro Lt) as [R|R];[exact R|contradiction].
Qed.
Variable root : nat -> LineLevel -> bool.
Hypothesis Root : lin3ya7_rest.rootGives root.
Definition gapAt (N:nat) (r:LineLevel) : Prop := LROWGAP N (Z.to_nat (lM r)) (Z.to_nat (startZ r)) (Z.to_nat (endZ r)).
Let Core := lin3ya7_rest.core_plain tab_line root given_line Root.
Lemma tab_or N r : tab_line N r=true \/ gapAt N r.
Proof. unfold tab_line,gapAt. destruct (lrowgap_dec _ _ _ _);[right;assumption|left;reflexivity]. Qed.
Local Notation T1 := (fun (_:nat) (_:LineLevel)=>true).
(* any exit after a root law: lin3ya7_rest.coreGives without a table *)
Theorem core_or z r QE QE' fr qe : lin3ya7_rest.headFacts root z r -> let N:=S (S (S (S z))) in let m:=Z.to_nat (lM r) in let CR:=startAt r m in
 CR<S QE' -> Z.of_nat QE'=endZ r -> CR<=QE -> (lin3e573_order.valueAt (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) QE 0<=lin3e9_unit.AP (upperP (level N)))%Z ->
 lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws h,readyAt N CR h -> lin3f27_fold.rowsGrow ws+lin3f27_link.rowGrow (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) CR (S QE')<=8*dP (lin3e584_row.profile (level N) (S (S z))) ->
  winOK N (S z) CR (S QE) qe (lin3f27_fold.rowsGrow ws+lin3f27_link.rowGrow (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) CR (S QE))) ->
 lin3ya7_rest.stepFrom N \/ gapAt N r.
Proof.
 intros HF N m CR A B C D E F W. destruct (tab_or N r) as [T|G];[left|right;exact G].
 exact (Core z r QE QE' fr qe HF T A B C D E F W).
Qed.
(* THE THREE ENDINGS of lin3xw5's LineGood *)
Theorem pass_or N r : lin3ya7_rest.passG T1 root N r=true -> LineStopK N KPass -> lin3ya7_rest.stepFrom N \/ gapAt N (lin3xe1_wire.asPass r).
Proof.
 intros H P. destruct (tab_or N (lin3xe1_wire.asPass r)) as [T|G];[left|right;exact G].
 apply (lin3ya7_rest.pass_rest tab_line root Core N r);[|exact P]. unfold lin3ya7_rest.passG in *. rewrite T. exact H.
Qed.
Theorem late_or N r : lin3ya7_rest.lateG T1 root N r=true -> latePass N -> lin3ya7_rest.stepFrom N \/ gapAt N r.
Proof.
 intros H P. destruct (tab_or N r) as [T|G];[left|right;exact G].
 apply (lin3ya7_rest.late_rest tab_line root Core N r);[|exact P]. unfold lin3ya7_rest.lateG in *. rewrite T. exact H.
Qed.
Theorem gone_or N r : lin3ya7_rest.goneG T1 root N r=true -> lin3ya7_rest.goneStop N -> lin3ya7_rest.stepFrom N \/ gapAt N r.
Proof.
 intros H P. destruct (tab_or N r) as [T|G];[left|right;exact G].
 apply (lin3ya7_rest.gone_rest tab_line root Core N r);[|exact P]. unfold lin3ya7_rest.goneG in *. rewrite T. exact H.
Qed.
End WidthS.
