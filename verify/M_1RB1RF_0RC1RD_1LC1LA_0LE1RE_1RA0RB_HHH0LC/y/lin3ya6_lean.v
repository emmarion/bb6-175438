(* lin3ya6_lean (stage lin3ya6): THE PINCH AND FOLD PARTS WITH THE ROWS A MAP OF RUNS, so that a leaning row (lin3xv4, price between AP and the toll) may stand anywhere.
     EntryBL, EntryAgainL : lin3ya6_parts.EntryB / EntryAgain with a map B in place of a list of rows; old_B, old_again : the lists are instances;
     product_BL, product_againL : stop x walk x root law x arrival x rows (RowsL), over lin3ya8_z_xv4_prod;
     lean_again : row two leaning is walked once more by the occupied root at C = 3 mod 4 (lin3ya6_again.low_again, any price under the toll);
     entry_lean, entry_plainL, entry_carryL : the arrival with row two leaning, ordinary (SecondLaw), or bare at 0 mod 4, over any rows that pass (PassL);
     pass_carryL : row three bare at 0 mod 4 over a paid row four, rows five and up any mixture without a carry.
   Level a variable, no cap, no width. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_parts lin3ya6_three lin3ya6_again lin3ya6_rows lin3xv4_visit lin3xv4_state lin3xv4_pass lin3xv4_two lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_prod lin3ya8_z_xv4_entry lin3ya8_z_xt2_prod lin3xt2_prod lin3ya3_z_xs4_stop lin3ya3_z_xs4_product lin3xs4_parts lin3xi2_seed lin3xi2_visit lin3xi2_spent lin3xu0_row lin3xu0_state lin3xu0_arr lin3xu0_walk lin3xu0_arrive lin3xu8_carry lin3xu8_pass lin3f34_rows lin3f27_fold lin3f27_link lin3i48_shape lin3i49_final lin3i22_rear lin3v05_end lin3e786_fields lin3e786_test lin3e786_switch lin3e766_view lin3e765_back lin3e763_chain lin3e650_root lin3e584_row lin3e584_plan lin3e729_inner lin3e572_depth lin3e572_real lin3e565_tail lin3e653_start lin3e437_six lin3e554_source lin3e668_law lin3e671_law lin3e570_row lin3e227_upper lin3e767_four.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e221_loop lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3xu0_state lin3xv4_state.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation topOK := lin3ya3_z_xs4_product.topOK.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation WalkG := lin3ya8_z_xt2_prod.WalkG.
Local Notation RowsL := lin3ya8_z_xv4_prod.RowsL.
Local Notation PassL := lin3xv4_entry.PassL.
Local Notation again := lin3ya6_three.again.
Local Notation gF := lin3xt2_prod.gF.
Local Notation atRootB := lin3xi2_seed.atRootB.
Local Notation RootLawB := lin3ya6_parts.RootLawB.
Local Notation RootLawAgain := lin3ya6_parts.RootLawAgain.
Local Opaque horizonX horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt rootDate.
Section Parts.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation d2 := (lin3e437_six.secondD k).
Local Notation r2 := (lin3e554_source.initialUpper k).
Definition steps : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Definition EntryBL (B:list run->list run) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists c X,src -[tm]->+ c /\ topOK n0 z X /\ atRootB n (B X) c.
Definition EntryAgainL (B B1:list run->list run) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists c X,src -[tm]->+ c /\ topOK n0 z X /\ atRootB n (B X) c /\ again k (B X) (B1 X).
Theorem old_B ws : lin3ya6_parts.EntryB n0 z ws -> EntryBL (rowsRuns ws). Proof. intro E. exact E. Qed.
Theorem old_again ws ws1 : lin3ya6_parts.EntryAgain n0 z ws ws1 -> EntryAgainL (rowsRuns ws) (rowsRuns ws1). Proof. intro E. exact E. Qed.
Theorem with_again B B1 : EntryBL B -> (forall X,again k (B X) (B1 X)) -> EntryAgainL B B1.
Proof. intros E A src Start Nx. destruct (E src Start Nx) as (c & X & R1 & Top & At). exists c,X. exact (conj R1 (conj Top (conj At (A X)))). Qed.
Theorem product_BL mm R B : k=z+7 -> StopOK n z mm -> WalkG n0 mm R -> RootLawB n0 R -> EntryBL B -> RowsL n0 z (gF R) B -> steps.
Proof.
 intros Kz St W L E Rw. refine (lin3ya8_z_xv4_prod.product_levelL n0 z mm R B Kz St W _ Rw).
 intros src Start Nx. destruct (E src Start Nx) as (c & X & R1 & Top & At). destruct (L _ c At) as (dst & R2 & Site).
 exists dst,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top Site)].
Qed.
Theorem product_againL mm R B B1 : k=z+7 -> StopOK n z mm -> WalkG n0 mm R -> RootLawAgain n0 R -> EntryAgainL B B1 -> RowsL n0 z (gF R) B1 -> steps.
Proof.
 intros Kz St W L E Rw. refine (lin3ya8_z_xv4_prod.product_levelL n0 z mm R B1 Kz St W _ Rw).
 intros src Start Nx. destruct (E src Start Nx) as (c & X & R1 & Top & At & Ag). destruct (L _ _ c Ag At) as (dst & R2 & Site).
 exists dst,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top Site)].
Qed.
Hypotheses (Kz:k=z+7) (Z1:1<=z).
Lemma l7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem two_mapL B (src:Q*tape) : PassL n0 z B -> nextAt n0 z false (Wk n z) src -> exists mid X,src -[tm]->+ mid /\ topOK n0 z X /\ lin3e729_inner.beforeTwo n (B X) mid.
Proof. intros P. exact (lin3ya8_z_xv4_entry.two_map n0 z Kz Z1 (Z.le_refl _) B src P). Qed.
(* ROW TWO LEANS *)
Theorem entry_lean B : LeanF k 0 -> PassL n0 z B -> EntryBL (fun X=>erowB k 0 false Lean (B X)).
Proof.
 intros Lf Ps src Start Nx. destruct (two_mapL B src Ps Nx) as (mid & X & R1 & Top & Bt). destruct (lin3xv4_two.lean_two n0 _ mid l7 Lf Bt) as (root & R2 & At).
 exists root,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top At)].
Qed.
Theorem lean_again T : LeanF k 0 -> again k (erowB k 0 false Lean T) (erowB k 0 true Lean T).
Proof.
 intro Lf. pose proof l7 as K. pose proof Lf as (_ & _ & _ & _ & _ & Last).
 pose proof (proj2 (lin3xv4_link.band _ _ _ _ _ (lean_date k 0 K ltac:(lia) (rM k 0) Lf (le_n _) Last))) as Ch.
 unfold again. cbv zeta. eexists. eexists. split;[exact (lin3ya6_again.low_again k C _ K (lin3e671_law.root_date k K) Ch)|reflexivity].
Qed.
(* ROW TWO ORDINARY *)
Theorem entry_plainL w2 B : lin3xs4_parts.SecondLaw n0 C w2 -> PassL n0 z B -> EntryBL (fun X=>rowsRuns [w2] (B X)).
Proof.
 intros (S2 & Sl) Ps src Start Nx. pose proof l7 as K. destruct (two_mapL B src Ps Nx) as (mid & X & R1 & Top & Bt).
 destruct (lin3e786_fields.to_root n _ mid K (proj1 (lin3e786_test.second_decides k K) S2) Bt) as (root & R2 & At).
 exists root,X. split;[exact (progress_trans _ _ _ _ R1 R2)|]. split;[exact Top|]. rewrite <-Sl. exact (lin3ya6_parts.root_bare n0 _ root At).
Qed.
Theorem plain_again w2 w3 T : C mod 4=3 -> 12<=C -> lin3xs4_parts.SecondLaw n0 C w2 -> lin3xs4_parts.SecondLaw n0 (S C) w3 -> again k (rowsRuns [w2] T) (rowsRuns [w3] T).
Proof. intros M L (_ & S2) (_ & S3). rewrite <-S2,<-S3. exact (lin3ya6_again.any_again k T l7 M L). Qed.
(* ROW TWO BARE AT 0 mod 4, row three paid (its deadline one later): the text of lin3xv6_entry.entry_carry over any rows four and up *)
Theorem entry_carryL B : Fact k 0 Carry -> Fact k 1 Paid -> PassL n0 z (fun R=>rowsRuns [rowV k 1 false Paid] (B R)) ->
 EntryBL (fun X=>rowsRuns [rowV k 0 false Carry] (rowsRuns [rowV k 1 true Paid] (B X))).
Proof.
 intros F2 (Yh & Pd) Tl src Start Nx. pose proof l7 as K.
 destruct (two_mapL _ src Tl Nx) as (mid & X0 & R1 & Top & Bt). cbv beta in Bt.
 cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & M4 & C5 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. destruct O as (Ev & _ & X12 & _ & Toll & _). change (rU k 0) with x in M4.
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 change (horizonY k<thirdLength x) in Yh.
 assert (Ce:forall m,lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) m) by (intro m;right;rewrite (lin3i49_final.third_base k K);exact Pd).
 set (A:=B X0) in *.
 assert (Row:forall b,rowsRuns [rowV k 1 b Paid] A=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (if b then S (thirdLength x) else thirdLength x) A).
 { intro b. rewrite (lin3i48_shape.retry_row _ _ _ _ A (Ce _)),(lin3i49_final.third_base k K). destruct b;reflexivity. }
 rewrite (Row false) in Bt.
 assert (X3:(3<=4^Z.of_nat (dP d2))%Z) by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP d2))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia).
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 X12) ltac:(change (2*rowPrice d2 r2 x<=11*4^Z.of_nat (dP d2))%Z in C5;clear - C5 X3;lia) Tp Toll Yh Bt) as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns [rowV k 0 false Carry] (rowsRuns [rowV k 1 true Paid] A)).
 { rewrite (Row true). unfold lin3xi2_visit.extraTwo. cbv zeta.
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ M4)). reflexivity. }
 rewrite Ex in Ar,Re.
 exists m1,X0. split;[exact (progress_trans _ _ _ _ R1 Run1)|]. split;[exact Top|exact (conj Ar (conj Re Logic.I))].
Qed.
Theorem carry_again T : C mod 4=3 -> Fact k 0 Carry -> again k (rowsRuns [rowV k 0 false Carry] T) (rowsRuns [rowV k 0 true Carry] T).
Proof.
 intros M F2. cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & _). change (lin3xu0_walk.evenRow (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (horizonX k) (S (finalK k))) in O. destruct O as (Ev & _ & _ & _ & Tl & _).
 exact (lin3ya6_rows.row_again k (lin3xu0_walk.bareSlot k 0) T l7 Ev Tl).
Qed.
(* ROWS FIVE AND UP, any mixture without a carry: lin3xu8_carry.descent_up with the rows of lin3xv4_pass *)
Theorem descent_upL us : length us=z -> lin3xv4_pass.noCarryE us=true -> eFacts k 3 us ->
 forall i R c,i<=z -> lin3e650_root.callerState n (lin3e763_chain.windowRows k i) (lin3e584_row.profile k (S i)) (lin3e584_plan.amount k (S i)) R (lin3e765_back.indexAge k i) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e650_root.callerState n (lin3e763_chain.windowRows k 0) (lin3e584_row.profile k 1) (lin3e584_plan.amount k 1) (erowsB k 3 false (firstn i us) R) (lin3e765_back.indexAge k 0) [] dst.
Proof.
 intros Ln N Fs i. pose proof l7 as K. induction i as [|i IH];intros R c I Start.
 - exists c. split;[apply evstep_refl|exact Start].
 - pose proof (lin3xv4_pass.factsE_nth k us 3 i Fs ltac:(lia)) as F1. pose proof (lin3xv4_pass.nocarryE_nth us i N ltac:(lia)) as Nc1.
   destruct (lin3xv4_pass.upE n i R c _ K ltac:(lia) Nc1 F1 Start) as (mid & Run & At).
   destruct (IH _ mid ltac:(lia) At) as (dst & Move & Done).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Move)|].
   rewrite (lin3xu8_pass.firstn_snoc us (0%Z,Reg Paid) i ltac:(lia)),lin3xv4_pass.erowsB_snoc by exact (lin3xv4_pass.nocarryE_firstn us _ N).
   rewrite firstn_length,Nat.min_l by lia. exact Done.
Qed.
Theorem pass_carryL us : length us=z -> lin3xv4_pass.noCarryE us=true -> Fact k 1 Carry -> Fact k 2 Paid -> eFacts k 3 us ->
 PassL n0 z (fun R=>rowsRuns [rowV k 1 false Carry;rowV k 2 true Paid] (erowsB k 3 false us R)).
Proof.
 intros Ln N F3 F4 Fs R c Start. destruct (descent_upL us Ln N Fs z R c (le_n z) Start) as (d1 & Run1 & At1). rewrite firstn_all2 in At1 by lia.
 destruct (lin3xu8_carry.four_carry n _ d1 Paid l7 F3 eq_refl F4 At1) as (d2 & Run2 & At2).
 exists d2. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact At2].
Qed.
End Parts.
