(* lin3xu0_arrive (stage lin3xu0, ROWGEN): WHAT THE ENTRY LEAVES, for a list of row states (rows three and up).
   arr_law: quiet states (Paid, Tall, Tie, Odd) in every row four and up, any state in row three except Carry        -> the tail of lin3xe2_rows (tailX), okTail
   carry_law: row three CARRY (unpaid at 0 mod 4, price at most 4 tops), row four paid, the later rows quiet          -> the entry leaves the bare row, row four with its deadline raised by one, the rest unchanged.
   NOT here, because no arrival law exists for it at all: a row four or later unpaid at an even date (lin3e766_roll.retryTest is false, so entryPrices is false). *)
From L3 Require lin3xu0_row lin3xu0_walk lin3xu0_state lin3xu0_cancel lin3xe2_rows lin3e771_rows lin3e771_third lin3e772_rows lin3e768_both lin3e767_fund lin3xt0_num lin3e668_law lin3f59_rows lin3e671_law lin3e573_order lin3e93_sweep lin3e111_marg lin3e729_caller lin3e772_index.
From L3 Require lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e756_wide lin3e765_back lin3e766_base lin3e766_roll lin3e766_view lin3e767_back lin3e767_four lin3e767_law lin3e767_paid lin3e767_rows lin3e766_rows lin3e768_choose lin3e769_test lin3e772_test lin3e774_residue lin3e775_choice lin3e776_step lin3e777_child lin3e777_choice lin3e777_step lin3e785_join lin3f27_fold lin3f27_link lin3f34_rows lin3f49_data lin3f49_tail lin3i14_e785_join lin3i14_f49_tail lin3i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3w12_guards lin3w36_row lin3w54_third lin3w54_spent lin3w54_wlevel lin3e566_law lin3e41_fin lin3e565_tail lin3i04_ten lin3f29_tail lin3i14_f29_tail lin3e572_depth lin3e572_real lin3xe2_row lin3e223_place.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowsAll2 := lin3w03_size.rowsAll2.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation gfront := lin3i42_link.gfront.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation d3 k := (d4K k 0 0 0).
Local Notation r3 k := (thirdValue k 0).
Local Notation m3 k := (thirdLength (horizonX k)).
From L3 Require lin3ya2_lean.
From L3 Require Import lin3xe2_rows lin3xu0_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Definition quiet (st:rstate) : bool := match st with Spent | Carry => false | _ => true end.
(* one row four or later, quiet *)
Theorem up_same k i st : quiet st=true -> Fact k (S (S i)) st -> rowV k (S (S i)) false st=rowP k i /\ okRow (profile k i) (amount k i) (ud k i) (md k i) (3+i).
Proof.
 intros Q F. unfold rowP. rewrite <-(lin3xu0_row.up_date k i),<-(lin3xu0_row.up_dead k i).
 change (profile k i) with (rD k (S (S i))). change (amount k i) with (rR k (S (S i))). set (j:=S (S i)) in *. change (3+i) with (S j). clearbody j.
 unfold okRow,rowX. destruct st;try discriminate Q;cbn [Fact] in F;cbv zeta in F.
 - rewrite (low_paid _ _ _ _ (proj2 F)). split;[reflexivity|discriminate].
 - rewrite (low_paid _ _ _ _ (proj2 F)). split;[reflexivity|discriminate].
 - rewrite (low_met (rD k j) (rR k j) (rU k j) (rM k j) (Nat.eq_le_incl _ _ (eq_sym F))). split;[reflexivity|discriminate].
 - destruct F as (G & O). pose proof O as (_ & J & _ & Tl & _). rewrite (low_true (rD k j) (rR k j) (rU k j) (rM k j) ltac:(lia) Tl). split;[reflexivity|intros _;exact (conj G O)].
Qed.
Lemma extra_false k : rM k 1<=rU k 1 \/ rU k 1 mod 2=1 \/ (tollL (PL k 3)<=rowPrice (d3 k) (r3 k) (horizonY k))%Z -> lin3e768_choose.extra k=false.
Proof.
 intro H. unfold lin3e768_choose.extra,lin3e768_choose.missing. cbv zeta. change (rM k 1) with (m3 k) in H. change (rU k 1) with (horizonY k) in H. destruct H as [H|[H|H]].
 - rewrite (proj2 (Nat.ltb_ge _ _) H). reflexivity.
 - rewrite H. rewrite andb_false_r. reflexivity.
 - change (dP (d3 k)) with (PL k 3). rewrite (proj2 (Z.ltb_ge _ _) H). apply andb_false_r.
Qed.
Theorem three_same k st : 7<=k -> st<>Carry -> Fact k 1 st -> rowV k 1 false st=row3 k /\ okThird k.
Proof.
 intros K N F. destruct st;try (exfalso;exact (N eq_refl));cbn [Fact] in F;cbv zeta in F.
 1,2:destruct F as (J & Pd);change (tollL (PL k 3)<=rowPrice (d3 k) (r3 k) (horizonY k))%Z in Pd;
  pose proof (extra_false k (or_intror (or_intror Pd))) as Ex;pose proof (low_paid (d3 k) (r3 k) (horizonY k) (m3 k) Pd) as Nl;
  (split;[unfold row3,rowX;rewrite Ex,Nl;reflexivity|right;split;[exact Ex|unfold okRow;rewrite Nl;discriminate]]).
 - pose proof (extra_false k (or_introl (Nat.eq_le_incl _ _ (eq_sym F)))) as Ex. change (horizonY k=m3 k) in F.
   pose proof (low_met (d3 k) (r3 k) (horizonY k) (m3 k) (Nat.eq_le_incl _ _ (eq_sym F))) as Nl.
   split;[unfold row3,rowX;rewrite Ex,Nl;reflexivity|right;split;[exact Ex|unfold okRow;rewrite Nl;discriminate]].
 - destruct F as (G & O). pose proof O as (Od & J & _ & Tl & _). pose proof (extra_false k (or_intror (or_introl Od))) as Ex.
   change (S (horizonY k)<m3 k) in J. pose proof (low_true (d3 k) (r3 k) (horizonY k) (m3 k) ltac:(lia) Tl) as Nl.
   split;[unfold row3,rowX;rewrite Ex,Nl;reflexivity|right;split;[exact Ex|intros _;exact (conj G O)]].
 - destruct F as (O & M4 & Ch). destruct O as (Ev & J & X12 & Cap & Tl & Toll & H0 & Last). pose proof (lin3ya2_lean.row_three_big k K ltac:(lia) M4) as Bg.
   assert (S3:lin3w54_third.thirdSpent k).
   { unfold lin3w54_third.thirdSpent. cbv zeta. change (horizonY k) with (rU k 1). split;[exact M4|]. split;[exact J|]. split;[lia|]. split;[exact Tl|]. split;[exact Cap|].
     split;[unfold lin3e774_residue.scale;exact Ch|]. split;[exact Toll|]. exact (conj H0 Last). }
   split;[|left;exact S3]. unfold row3. rewrite (lin3w54_third.extra_even k S3). unfold lin3f34_rows.paidRow. cbv zeta. rewrite (lin3i49_final.third_base k K). reflexivity.
Qed.
Lemma ups_same k us : forall i,List.forallb (fun p=>quiet (snd p)) us=true -> Facts k (S (S i)) us ->
 rowsV k (S (S i)) false us=List.map (rowP k) (List.seq i (length us)) /\ forall a,i<=a<i+length us -> okRow (profile k a) (amount k a) (ud k a) (md k a) (3+a).
Proof.
 induction us as [|[U st] us IH];intros i Q F;[split;[reflexivity|intros a A;cbn [length] in A;lia]|].
 cbn [List.forallb snd] in Q. apply andb_prop in Q. destruct Q as (Q0 & Q). cbn [Facts] in F. destruct F as (F0 & _ & _ & F).
 destruct (IH (S i) Q F) as (A & B). destruct (up_same k i st Q0 F0) as (E & O). cbn [rowsV length List.seq List.map]. split.
 - rewrite E. f_equal. destruct st;try discriminate Q0;exact A.
 - intros a Ha. destruct (Nat.eq_dec a i) as [->|Ne];[exact O|exact (B a ltac:(lia))].
Qed.
(* QUIET ROWS: the tail of lin3xe2_rows *)
Theorem arr_tail k z U3 s3 us : 7<=k -> length us=S z -> s3<>Carry -> List.forallb (fun p=>quiet (snd p)) us=true -> Facts k 1 ((U3,s3)::us) ->
 rowsV k 1 false ((U3,s3)::us)=tailX k z /\ okTail k z.
Proof.
 intros K Ln N Q F. cbn [Facts] in F. destruct F as (F3 & _ & _ & F). destruct (three_same k s3 K N F3) as (E3 & O3). destruct (ups_same k us 0 Q F) as (E & O). rewrite Ln in E,O.
 split;[|split;[exact O3|intros i Hi;exact (O i ltac:(lia))]].
 unfold tailX. rewrite <-E3. cbn [rowsV]. f_equal. destruct s3;try exact E. exfalso. exact (N eq_refl).
Qed.
(* ---- ROW THREE CARRY *)
Definition cap4 k j : Prop := (rowPrice (rD k j) (rR k j) (rU k j)<=4*4^Z.of_nat (dP (rD k j)))%Z.
Definition behindUp k z : list rowD := List.map (rowP k) (List.seq 1 z).
Lemma behind_runs k z : forall T,okUp k (S z) -> lin3e771_rows.behind k z T=rowsRuns (behindUp k z) T.
Proof.
 induction z as [|z IH];intros T H;[reflexivity|]. unfold behindUp in *. rewrite List.seq_S,List.map_app,lin3f34_rows.rowsRuns_app. cbn [lin3e771_rows.behind].
 rewrite (IH _ (fun i Hi=>H i ltac:(lia))). f_equal. exact (one_runs _ _ _ _ _ T (H (S z) ltac:(lia))).
Qed.
Definition carryTail k z : list rowD := rowV k 1 false Carry::rowV k 2 true Paid::behindUp k z.
Section CarryThree.
Variables (k z:nat).
Hypothesis Kz : k=z+7.
Hypothesis F : Fact k 1 Carry.
Hypothesis C4 : cap4 k 1.
Hypothesis Up : okUp k (S z).
Hypothesis P4 : (tollL (dP (rD k 2))<=rowPrice (rD k 2) (rR k 2) (rU k 2))%Z.
Lemma c_extra : lin3e768_choose.extra k=true.
Proof.
 destruct F as (O & _). destruct O as (Ev & J & X12 & Cap & Tl & _). unfold lin3e768_choose.extra,lin3e768_choose.missing. cbv zeta.
 change (rU k 1) with (horizonY k) in *. change (rM k 1) with (m3 k) in J. change (rD k 1) with (d3 k) in Tl. change (rR k 1) with (r3 k) in Tl.
 rewrite (proj2 (Nat.ltb_lt (horizonY k) (m3 k)) ltac:(lia)),(proj2 (Nat.eqb_eq _ _) Ev),(proj2 (Z.ltb_lt _ _) Tl). reflexivity.
Qed.
Lemma c_carry : lin3e768_choose.needsCarry k=true.
Proof. destruct F as (_ & M4 & _). change (rU k 1) with (horizonY k) in M4. unfold lin3e768_choose.needsCarry. rewrite M4. reflexivity. Qed.
Lemma c_short : lin3e775_choice.takeShort k=false.
Proof.
 destruct F as (_ & _ & _ & Ch). unfold lin3e775_choice.takeShort. rewrite c_extra. cbn [andb]. apply Z.ltb_ge. exact Ch.
Qed.
Lemma c_band : lin3e769_test.bandCheck k=false.
Proof.
 unfold lin3e769_test.bandCheck. cbv zeta. rewrite c_extra,c_carry. unfold lin3e769_test.slotTest. cbv zeta. cbn [negb andb]. rewrite orb_false_r.
 rewrite (proj2 (Z.ltb_ge _ _)). reflexivity. unfold cap4 in C4. change (rowPrice (d3 k) (r3 k) (horizonY k)<=4*4^Z.of_nat (dP (d3 k)))%Z in C4. lia.
Qed.
Theorem carry_runs w (R:list run) : lin3e776_step.shortRows k z w R=rowsRuns (carryTail k z) (runsZ (dP (profile k (S z))) w R).
Proof.
 unfold lin3e776_step.shortRows. rewrite c_short. unfold lin3e772_rows.mergeRows. rewrite c_band,c_carry.
 assert (N:lin3f34_rows.rowNormal (lin3f34_rows.extraFourth k)) by (right;exact P4).
 rewrite (lin3f34_rows.extra_third_rows k _ (proj1 (proj1 F)) N). unfold lin3e771_rows.tailOf,lin3e766_rows.shiftRuns. cbv zeta. replace (k-7-z) with 0 by lia. replace (S z+0) with (S z) by lia.
 rewrite (behind_runs k z _ Up). unfold carryTail. cbn [lin3f27_fold.rowsRuns]. unfold lin3f34_rows.extraRow. cbv zeta. rewrite (lin3i49_final.third_base k ltac:(lia)). reflexivity.
Qed.
Theorem carry_entry : lin3e785_join.entryPrices k z Inner.
Proof.
 unfold lin3e785_join.entryPrices,lin3e777_step.switchPrices,lin3e767_law.AbovePrices,lin3e777_choice.thirdSwitch.
 replace (k-7-z) with 0 by lia. split;[split;[exact (up_tests k z Up)|exact Logic.I]|]. intros _.
 destruct F as (_ & _ & _ & Ch). change (15*lin3e772_index.chargeAt (PL k 3) (rowPrice (d3 k) (r3 k) (horizonY k))<=352*4^Z.of_nat (PL k 3))%Z in Ch.
 unfold lin3e777_child.switchBand,lin3e772_test.excessPrice.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PL k 3)) ltac:(lia) ltac:(lia)). unfold lin3e774_residue.scale in *. lia.
Qed.
(* the entry's tail is known only up to an equality through the rows; rows are prefixes (lin3xu0_cancel), so it is known *)
Lemma same_tail w w' (R:list run) : lin3e768_choose.rear k (lin3e767_rows.aboveSaved k z 0 w R)=lin3e768_choose.rear k (lin3e767_rows.aboveSaved k z 0 w' R) ->
 runsZ (dP (profile k (S z))) w R=runsZ (dP (profile k (S z))) w' R.
Proof.
 unfold lin3e768_choose.rear. rewrite c_extra,c_carry. intro E. pose proof (lin3xu0_cancel.pre_inj _ _ _ (lin3xu0_cancel.pre_both k) E) as E1. unfold lin3e767_rows.aboveSaved,lin3e766_rows.shiftRuns in E1. cbv zeta in E1.
 replace (S z+0) with (S z) in E1 by lia. rewrite !(up_runs k z _ Up) in E1. exact (lin3xu0_cancel.pre_inj _ _ _ (lin3xu0_cancel.pre_rows _) E1).
Qed.
Theorem carry_info t u r (R U:list run) : lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r k z) R U ->
 exists w,lin3f49_tail.tenFull k z 0 w /\ lin3f29_tail.stableTail t u r k z R /\ U=rowsRuns (carryTail k z) (runsZ (dP (profile k (S z))) w R).
Proof.
 intro H. destruct (lin3f49_tail.short_v k t u r z Inner R U ltac:(discriminate) H) as (_ & St & (w & w' & EU & ER & _ & Ex)).
 replace (k-7-z) with 0 in * by lia. exists w'. split;[exact Ex|]. split;[exact St|]. rewrite EU,carry_runs,(same_tail w w' R ER). reflexivity.
Qed.
Theorem carry_info_ice u r (R U:list run) : lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r k z) R U ->
 exists w,lin3f49_tail.tenFull k z 0 w /\ lin3i14_f29_tail.stableTail true u r k z R /\ U=rowsRuns (carryTail k z) (runsZ (dP (profile k (S z))) w R).
Proof.
 intro H. destruct (lin3i14_f49_tail.short_v k true u r z Inner R U ltac:(discriminate) H) as (_ & St & (w & w' & EU & ER & _ & Ex)).
 replace (k-7-z) with 0 in * by lia. exists w'. split;[exact Ex|]. split;[exact St|]. rewrite EU,carry_runs,(same_tail w w' R ER). reflexivity.
Qed.
End CarryThree.
