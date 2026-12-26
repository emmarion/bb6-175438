From L3 Require lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e756_wide lin3e765_back lin3e766_base lin3e766_roll lin3e766_view lin3e767_back lin3e767_four lin3e767_law lin3e767_paid lin3e767_rows lin3e766_rows lin3e768_choose lin3e769_test lin3e772_test lin3e774_residue lin3e775_choice lin3e776_step lin3e777_child lin3e777_choice lin3e777_step lin3e785_join lin3f27_fold lin3f27_link lin3f34_rows lin3f49_data lin3f49_tail lin3i14_e785_join lin3i14_f49_tail lin3i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3w12_guards lin3w36_row lin3w54_third lin3w54_spent lin3w54_wlevel lin3e566_law lin3e41_fin lin3e565_tail lin3i04_ten lin3f29_tail lin3i14_f29_tail lin3e572_depth lin3e572_real lin3xe2_row lin3e223_place.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt.
(* lin3xe2_rows: THE ROWS OF A LEVEL WITH THE ROW INDEX A VARIABLE.
   rowX d r u m = the row as the machine leaves it, whether its price is paid, its deadline is met, or it is unpaid at an odd date.
   upRows k n = rows four, five, ... (n of them); row3 = row three (it may also be unpaid at an even date, lin3w54_third.thirdSpent).
   Any number of the rows may be unpaid at the same time.  Every statement about the list is an induction over the rows. *)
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
Definition md k i : nat := match i with 0 => thirdLength (horizonY k) | S j => indexAge k j end.
Definition ud k i : nat := limitAt (profile k i) (amount k i) (md k i).
Definition isLow d r u m : bool := ((u<?m)%nat && (rowPrice d r u<?tollL (dP d))%Z)%bool.
Definition rowX d r u m : rowD := if isLow d r u m then lin3xe2_row.lowOf d r u m else lin3f34_rows.rowOf d r u m.
Definition okRow d r u m i : Prop := isLow d r u m=true -> lin3xe2_row.ready d r u i /\ lin3xe2_row.oddRow d r u m.
Definition rowP k i : rowD := rowX (profile k i) (amount k i) (ud k i) (md k i).
Definition upRows k n : list rowD := List.map (rowP k) (List.seq 0 n).
Definition row3 k : rowD := if lin3e768_choose.extra k then lin3f34_rows.paidRow k else rowX (d3 k) (r3 k) (horizonY k) (m3 k).
Definition tailX k z : list rowD := row3 k::upRows k (S z).
Definition okThird k : Prop := lin3w54_third.thirdSpent k \/ (lin3e768_choose.extra k=false /\ okRow (d3 k) (r3 k) (horizonY k) (m3 k) 2).
Definition okUp k n : Prop := forall i,i<n -> okRow (profile k i) (amount k i) (ud k i) (md k i) (3+i).
Definition okTail k z : Prop := okThird k /\ okUp k (S z).
Lemma md_next k i : md k (S i)=thirdLength (ud k i).
Proof. destruct i as [|i];[reflexivity|exact (lin3i04_ten.index_step k i)]. Qed.
Lemma low_true d r u m : (u<m)%nat -> (rowPrice d r u<tollL (dP d))%Z -> isLow d r u m=true.
Proof. intros A B. unfold isLow. rewrite (proj2 (Nat.ltb_lt _ _) A),(proj2 (Z.ltb_lt _ _) B). reflexivity. Qed.
Lemma low_paid d r u m : (tollL (dP d)<=rowPrice d r u)%Z -> isLow d r u m=false.
Proof. intros B. unfold isLow. rewrite (proj2 (Z.ltb_ge _ _) B). apply andb_false_r. Qed.
Lemma low_met d r u m : m<=u -> isLow d r u m=false.
Proof. intros B. unfold isLow. rewrite (proj2 (Nat.ltb_ge _ _) B). reflexivity. Qed.
Lemma low_false d r u m : isLow d r u m=false -> lin3f34_rows.normalOK d r u m.
Proof.
 intro H. unfold isLow in H. unfold lin3f34_rows.normalOK. apply andb_false_iff in H.
 destruct H as [H|H];[left;apply Nat.ltb_ge;exact H|right;apply Z.ltb_ge;exact H].
Qed.
Lemma one_runs d r u m i T : okRow d r u m i -> lin3e766_view.retryRow d r u m T=rowsRuns [rowX d r u m] T.
Proof.
 intro H. unfold rowX. destruct (isLow d r u m) eqn:E.
 - destruct (H E) as (G & O). exact (lin3xe2_row.low_runs d r u m i G O T).
 - exact (lin3f34_rows.retry_one d r u m T (low_false d r u m E)).
Qed.
Lemma one_test d r u m i t : okRow d r u m i -> lin3e766_roll.retryTest d r t m u.
Proof.
 intros H J. destruct (isLow d r u m) eqn:E.
 - left. exact (proj1 (proj2 (H E))).
 - right. destruct (low_false _ _ _ _ E) as [L|L];[exfalso;lia|exact L].
Qed.
Lemma one_grow d r u m i ws ws' : okRow d r u m i -> rowsGrow ws<=rowsGrow ws' -> rowsGrow (rowX d r u m::ws)<=rowsGrow (lin3f34_rows.rowOf d r u m::ws').
Proof.
 intros H L. unfold rowX. destruct (isLow d r u m) eqn:E.
 - destruct (H E) as (G & O). pose proof (lin3xe2_row.low_grow d r u m i G O) as Gr.
   unfold lin3xe2_row.lowOf,lin3f34_rows.rowOf. cbn [lin3f27_fold.rowsGrow]. lia.
 - unfold lin3f34_rows.rowOf. cbn [lin3f27_fold.rowsGrow]. lia.
Qed.
Lemma up_next k n : upRows k (S n)=upRows k n++[rowP k n].
Proof. unfold upRows. rewrite List.seq_S,List.map_app. reflexivity. Qed.
Lemma up_len k n : length (upRows k n)=n.
Proof. unfold upRows. rewrite List.length_map,List.length_seq. reflexivity. Qed.
Lemma tail_len k z : length (tailX k z)=2+z.
Proof. unfold tailX. cbn [length]. rewrite up_len. reflexivity. Qed.
Theorem up_runs k n : forall T,okUp k (S n) -> lin3e767_back.aboveRuns k n T=rowsRuns (upRows k (S n)) T.
Proof.
 induction n as [|n IH];intros T H.
 - cbn [lin3e767_back.aboveRuns]. unfold lin3e767_four.fourthRear,lin3e766_base.fourthRuns.
   change (runsZ (Pnx (dP (profile k 0))) [] T) with T. exact (one_runs _ _ _ _ _ T (H 0 ltac:(lia))).
 - rewrite up_next,lin3f34_rows.rowsRuns_app,<-(IH _ (fun i Hi=>H i ltac:(lia))). cbn [lin3e767_back.aboveRuns].
   f_equal. exact (one_runs _ _ _ _ _ T (H (S n) ltac:(lia))).
Qed.
Theorem up_tests k n : okUp k (S n) -> lin3e767_back.aboveTests k n.
Proof.
 induction n as [|n IH];intro H.
 - exact (one_test _ _ _ _ _ 3 (H 0 ltac:(lia))).
 - split;[exact (IH (fun i Hi=>H i ltac:(lia)))|]. exact (one_test _ _ _ _ _ _ (H (S n) ltac:(lia))).
Qed.
Lemma grow_app a b : rowsGrow (a++b)=rowsGrow a+rowsGrow b.
Proof. induction a as [|[[[[d r] u] m] v] a IH];[reflexivity|]. cbn [app lin3f27_fold.rowsGrow]. rewrite IH. lia. Qed.
Theorem up_grow k n : okUp k (S n) -> rowsGrow (upRows k (S n))<=rowsGrow (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k n).
Proof.
 induction n as [|n IH];intro H.
 - exact (one_grow _ _ _ _ _ [] [] (H 0 ltac:(lia)) (le_n _)).
 - rewrite up_next. cbn [lin3i48_shape.aboveRows].
   change (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k n++[lin3i48_shape.aboveRow k n]) with ((lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k n)++[lin3i48_shape.aboveRow k n]).
   rewrite !grow_app. pose proof (IH (fun i Hi=>H i ltac:(lia))) as A.
   pose proof (one_grow _ _ _ _ _ [] [] (H (S n) ltac:(lia)) (le_n _)) as B.
   exact (Nat.add_le_mono _ _ _ _ A B).
Qed.
Theorem tail_grow k z : 7<=k -> okTail k z -> rowsGrow (tailX k z)<=rowsGrow (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z).
Proof.
 intros K (T & U). pose proof (up_grow k z U) as G. unfold tailX,row3. destruct T as [S3|(X & O)].
 - rewrite (lin3w54_third.extra_even k S3). pose proof (lin3w54_wlevel.grow_le k z K S3) as Gl.
   unfold lin3w54_face.rowsE,lin3i48_shape.rowsOf,lin3i48_shape.secondRow,lin3i48_shape.thirdRow,lin3f34_rows.paidRow in *. cbv zeta in *.
   cbn [lin3f27_fold.rowsGrow] in *. lia.
 - rewrite X. pose proof (one_grow _ _ _ _ _ _ _ O G) as A.
   unfold lin3i48_shape.thirdRow. cbv zeta. rewrite (lin3i49_final.third_base k K). exact A.
Qed.
Lemma third_runs k T : 7<=k -> okThird k -> lin3e768_choose.rear k T=rowsRuns [row3 k] T.
Proof.
 intros K [S3|(X & O)];unfold row3.
 - rewrite (lin3w54_third.rear_even k S3),(lin3w54_third.extra_even k S3). exact (lin3f34_rows.paid_third_rows k T (lin3w54_third.even_date k S3)).
 - unfold lin3e768_choose.rear. rewrite X. unfold lin3e766_base.thirdRuns. rewrite (lin3i49_final.third_base k K). exact (one_runs _ _ _ _ _ T O).
Qed.
Theorem tail_rear k z w R : 7<=k -> okTail k z ->
 lin3e768_choose.rear k (lin3e767_rows.aboveSaved k z 0 w R)=rowsRuns (tailX k z) (runsZ (dP (profile k (S z))) w R).
Proof.
 intros K (T & U). rewrite (third_runs k _ K T). unfold lin3e767_rows.aboveSaved,lin3e766_rows.shiftRuns. cbv zeta.
 replace (S z+0) with (S z) by lia. rewrite (up_runs k z _ U).
 change (tailX k z) with ([row3 k]++upRows k (S z)). rewrite lin3f34_rows.rowsRuns_app. reflexivity.
Qed.
Lemma tail_short k z w R : okThird k -> lin3e776_step.shortRows k z w R=lin3e768_choose.rear k (lin3e767_rows.aboveSaved k z (k-7-z) w R).
Proof.
 intros [S3|(X & _)].
 - rewrite (lin3w54_third.rows_even k S3),(lin3w54_third.rear_even k S3). reflexivity.
 - destruct (lin3f49_data.plain_short k X) as [TS BC]. exact (lin3f49_data.short_is_rear k z w R TS BC).
Qed.
Theorem tail_entry k z : k=z+7 -> okTail k z -> lin3e785_join.entryPrices k z Inner.
Proof.
 intros Kz (T & U). unfold lin3e785_join.entryPrices,lin3e777_step.switchPrices,lin3e767_law.AbovePrices,lin3e777_choice.thirdSwitch.
 replace (k-7-z) with 0 by lia. split;[split;[exact (up_tests k z U)|exact Logic.I]|]. intro E.
 destruct T as [S3|(X & _)];[|rewrite X in E;discriminate E].
 destruct S3 as (_ & _ & _ & _ & _ & Ch & _).
 unfold lin3e777_child.switchBand,lin3e772_test.excessPrice.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PL k 3)) ltac:(lia) ltac:(lia)). unfold lin3e774_residue.scale in *. lia.
Qed.
Theorem tail_info k t u r z (R U:list run) : k=z+7 -> okTail k z ->
 lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r k z) R U ->
 exists w,lin3f49_tail.tenFull k z 0 w /\ lin3f29_tail.stableTail t u r k z R /\ U=rowsRuns (tailX k z) (runsZ (dP (profile k (S z))) w R).
Proof.
 intros Kz O H.
 destruct (lin3f49_tail.short_v k t u r z Inner R U ltac:(discriminate) H) as (_ & St & (w & w' & EU & ER & _ & Ex)).
 rewrite (tail_short k z w R (proj1 O)) in EU. replace (k-7-z) with 0 in * by lia.
 exists w'. split;[exact Ex|]. split;[exact St|]. rewrite <-(tail_rear k z w' R ltac:(lia) O). congruence.
Qed.
Theorem tail_info_ice k u r z (R U:list run) : k=z+7 -> okTail k z ->
 lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r k z) R U ->
 exists w,lin3f49_tail.tenFull k z 0 w /\ lin3i14_f29_tail.stableTail true u r k z R /\ U=rowsRuns (tailX k z) (runsZ (dP (profile k (S z))) w R).
Proof.
 intros Kz O H.
 destruct (lin3i14_f49_tail.short_v k true u r z Inner R U ltac:(discriminate) H) as (_ & St & (w & w' & EU & ER & _ & Ex)).
 rewrite (tail_short k z w R (proj1 O)) in EU. replace (k-7-z) with 0 in * by lia.
 exists w'. split;[exact Ex|]. split;[exact St|]. rewrite <-(tail_rear k z w' R ltac:(lia) O). congruence.
Qed.
(* The scales of the rows, and the exit front of a row X. *)
Lemma row_scale k i mg f ws fs : rowsAll2 mg (dP (profile k (S i))) f ws fs -> rowsAll2 mg (Pnx (dP (profile k i))) f ws fs.
Proof. rewrite lin3w01_ties.scale_next. exact (fun H=>H). Qed.
Lemma all_cons mg d r u m v f f' ws fs : freeAt mg (d,r,u,m,v) f f' -> rowsAll2 (mg+1) (Pnx (dP d)) f' ws fs -> rowsAll2 mg (dP d) f ((d,r,u,m,v)::ws) (f'::fs).
Proof. intros (A & B) C. cbn [lin3w03_size.rowsAll2]. exact (conj eq_refl (conj A (conj B C))). Qed.
Lemma rowX_cons mg d r u m f f' ws fs : freeAt mg (rowX d r u m) f f' -> rowsAll2 (mg+1) (Pnx (dP d)) f' ws fs -> rowsAll2 mg (dP d) f (rowX d r u m::ws) (f'::fs).
Proof. unfold rowX. destruct (isLow d r u m);intros A B;exact (all_cons _ _ _ _ _ _ _ _ _ _ A B). Qed.
Theorem tail_all k z f f2 f3 fs w2 : 7<=k -> (let '(d,_,_,_,_):=w2 in dP d=Pnx (upperP k)) ->
 freeAt 10 w2 f f2 -> freeAt 11 (row3 k) f2 f3 -> rowsAll2 12 (dP (profile k 0)) f3 (upRows k (S z)) fs ->
 rowsAll2 10 (Pnx (upperP k)) f (w2::tailX k z) (f2::f3::fs).
Proof.
 intros K. destruct w2 as [[[[d r] u] m] v]. intros Ed A B C. unfold tailX. rewrite <-Ed at 1.
 assert (E3:Pnx (dP (d3 k))=dP (profile k 0)) by (rewrite (lin3i49_rows.dp4 k (k-7) ltac:(lia));reflexivity).
 refine (all_cons 10 d r u m v f f2 _ _ A _). change (10+1)%Z with 11%Z.
 rewrite Ed. change (Pnx (Pnx (upperP k))) with (dP (d3 k)).
 unfold row3 in *. destruct (lin3e768_choose.extra k).
 - unfold lin3f34_rows.paidRow in *. cbv zeta in *. refine (all_cons 11 _ _ _ _ _ f2 f3 _ _ B _). change (11+1)%Z with 12%Z.
   change (dP (lin3e572_depth.desc (lin3e572_real.thirdData k 0))) with (dP (d3 k)). rewrite E3. exact C.
 - refine (rowX_cons 11 _ _ _ _ f2 f3 _ _ B _). change (11+1)%Z with 12%Z. rewrite E3. exact C.
Qed.
