From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e584_row lin3e584_plan lin3e636_base lin3e653_find lin3e729_caller lin3e729_inner lin3e756_wide lin3e763_chain lin3e764_frame lin3e764_clock lin3e765_back
 lin3e767_four lin3e767_rows lin3e768_choose lin3e769_rows lin3e769_entry lin3e769_width lin3e690_price lin3e786_fields lin3e786_test lin3e786_switch lin3f27_fold lin3f49_tail lin3f29_tail
 lin3i14_f49_tail lin3i14_f29_tail lin3i14_e769_rows lin3i14_e769_entry lin3i14_e756_wide lin3i22_rear lin3v05_end lin3xs4_product lin3xs4_parts lin3xs4_stop
 lin3xu0_state lin3xu0_arr lin3xu8_carry lin3xu8_pass lin3xu8_pre lin3xu8_three lin3e766_view lin3e650_root lin3e762_edge lin3e570_row lin3e674_clock lin3e642_pay lin3e764_upper lin3e653_start lin3e666_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
(* lin3xu8_entry (stage lin3xu8, ROWGEN): WHAT THE ENTRY LEAVES when rows four and up are quiet or SPENT and row three is not Carry.  Level a variable (k = z+7).
   lin3xs4_parts.to_two needs TailLaw, whose first clause is the old price test lin3e785_join.entryPrices: it fails as soon as one row four or later is spent.
   Here the same chain without that test: the entry's history (lin3f49_tail.history_v, warm, and its ice copy) -> ten_rows (lin3xu8_pass.descent) -> lin3xu8_three.third_any,
   and the entry's two witnesses are one by lin3xu8_pre.same_tail8.
   two_gen / entry_gen : the conclusions of lin3xs4_parts.to_two / entry_compose for ANY rows tl above row two that pass (Pass tl: from the entry's caller state to row two's turn).
   pass_plain : row three any state but Carry, rows four and up quiet or spent.   pass_carry : row three Carry to the train cap, row four paid, rows five and up quiet or spent.
   entry_compose8 / entry_carry8 : EntryOK for the two.
   Mentions no margin / rOK / commonT. *)
Local Notation profile := lin3e584_row.profile.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsV := lin3xu0_state.rowsV.
Local Notation rowV := lin3xu0_state.rowV.
Local Notation Facts := lin3xu0_state.Facts.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation topOK := lin3xs4_product.topOK.
Local Notation EntryOK := lin3xs4_product.EntryOK.
Local Notation windowRows := lin3e763_chain.windowRows.
Section Entry.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Lemma ten_state w R c :
 lin3e636_base.clockState n (windowRows k z) T (lin3e570_row.rowIn (profile k (S z)) (lin3e762_edge.originR k z)) R 10 w c ->
 lin3e650_root.callerState n (windowRows k z) (profile k (S z)) (lin3e584_plan.amount k (S z)) (runsZ T w R) (lin3e765_back.indexAge k z) [] c.
Proof.
 intro C.
 pose proof (lin3e764_frame.carry_frame n z z 0 ltac:(lia) (le_n z)) as V.
 destruct (lin3e764_clock.ordinary k z) as [m site] eqn:Ord.
 destruct V as (L & Clock & _ & _).
 pose proof (lin3e764_upper.window_upper k z 0 (windowRows k z) _ m ltac:(lia) (lin3e763_chain.window_length k z) (lin3e653_start.computed_second k ltac:(lia)) Clock) as U. cbv beta iota in U.
 assert (M:m=10) by (pose proof (lin3e642_pay.left_enough 0);lia). subst m.
 unfold lin3e765_back.indexAge. rewrite Ord. exact (lin3e666_tail.clock_flexible _ _ _ _ R 10 w c _ [] C eq_refl).
Qed.
(* what the rows above row two do with the runs R the entry leaves: the only premise of the entry *)
Definition Pass (tl:list lin3f27_fold.rowD) : Prop := forall R c,
 lin3e650_root.callerState n (windowRows k z) (profile k (S z)) (lin3e584_plan.amount k (S z)) R (lin3e765_back.indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (rowsRuns tl R) dst.
Theorem two_gen tl (src:Q*tape) : Pass tl -> nextAt n0 z false (Wk n z) src ->
 exists mid X,src -[tm]->+ mid /\ topOK n0 z X /\ lin3e729_inner.beforeTwo n (rowsRuns tl X) mid.
Proof.
 intros Ps Nx. assert (K:7<=k) by lia.
 destruct Nx as [(b & v & T0 & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner) by (unfold lin3e769_width.outputRoute;destruct z as [|z'];[lia|reflexivity]).
   rewrite Zo in W.
   destruct (lin3f49_tail.history_v n b v _ _ z Inner src W ltac:(discriminate)) as (_ & c & P0 & Ten).
   replace (level n-7-z) with 0 in Ten by lia.
   destruct Ten as (s & p & rho & v' & R & w & Lo & Pay & Rear & C & H & Data).
   destruct Data as ((w0 & E0 & _ & Full) & St). replace (level n-7-z) with 0 in E0,Full by lia.
   pose proof (lin3xu8_pre.same_tail8 k z w w0 R E0) as Ew.
   rewrite Nat.add_0_r in C.
   destruct (Ps _ c (ten_state w R c C)) as (d2 & Run & At).
   exists d2,(runsZ T w0 R). split;[exact (progress_evstep_trans _ _ _ _ P0 Run)|].
   split;[exact (lin3xs4_parts.top_warm n0 z Kz Z1 Zb _ _ _ _ _ Full St Bv)|]. rewrite <-Ew. exact At.
 - assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (lin3i14_f49_tail.history_v n true u _ _ z Inner src W ltac:(discriminate)) as (_ & c & P0 & Ten).
   replace (level n-7-z) with 0 in Ten by lia.
   destruct Ten as (s & p & rho & v' & R & w & Lo & Pay & Rear & C & H & Data).
   destruct Data as ((w0 & E0 & _ & Full) & St). replace (level n-7-z) with 0 in E0,Full by lia.
   pose proof (lin3xu8_pre.same_tail8 k z w w0 R E0) as Ew.
   rewrite Nat.add_0_r in C.
   destruct (Ps _ c (ten_state w R c C)) as (d2 & Run & At).
   exists d2,(runsZ T w0 R). split;[exact (progress_evstep_trans _ _ _ _ P0 Run)|].
   split;[exact (lin3xs4_parts.top_ice n0 z Kz Z1 Zb _ _ _ _ Full St Af)|]. rewrite <-Ew. exact At.
Qed.
Theorem entry_gen R Cr w2 tl : Pass tl -> lin3xs4_parts.RootLaw n0 Cr R -> lin3xs4_parts.SecondLaw n0 Cr w2 -> EntryOK n0 z R (w2::tl).
Proof.
 intros Ps Rl (S2 & Sl) src Start Nx. destruct (two_gen tl src Ps Nx) as (mid & X & R1 & Top & Bt).
 assert (K:7<=k) by lia.
 destruct (lin3e786_fields.to_root n _ mid K (proj1 (lin3e786_test.second_decides k K) S2) Bt) as (root & R2 & At).
 destruct (Rl _ root At) as (c & R3 & Site). rewrite Sl in Site.
 exists c,X. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 R2) R3)|]. split;[exact Top|exact Site].
Qed.
Lemma rows_head U3 s3 us X : s3<>lin3xu0_state.Carry ->
 rowsRuns (rowsV k 1 false ((U3,s3)::us)) X=rowsRuns [rowV k 1 false s3] (rowsRuns (rowsV k 2 false us) X).
Proof. intro N. cbn [rowsV]. destruct s3;try (exfalso;exact (N eq_refl));reflexivity. Qed.
(* rows three and up: row three any state but Carry, rows four and up quiet or spent *)
Theorem pass_plain us U3 s3 : length us=S z -> lin3xu8_pass.noCarry us=true -> s3<>lin3xu0_state.Carry -> Facts k 1 ((U3,s3)::us) ->
 Pass (rowsV k 1 false ((U3,s3)::us)).
Proof.
 intros Ln N N3 F R c Start. cbn [Facts] in F. destruct F as (F3 & _ & _ & Fs). assert (K:7<=k) by lia.
 destruct (lin3xu8_pass.descent n z us Kz Ln N Fs z _ c (le_n z) Start) as (d1 & Run1 & At1).
 rewrite firstn_all2 in At1 by lia.
 destruct (lin3xu8_three.third_any n _ d1 s3 K N3 F3 At1) as (d2 & Run2 & At2).
 exists d2. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. rewrite (rows_head U3 s3 us _ N3). exact At2.
Qed.
(* row three Carry (to the train cap), row four paid, rows five and up quiet or spent *)
Theorem pass_carry us U3 U4 s4 : length us=z -> lin3xu8_pass.noCarry us=true -> lin3xu0_arr.okPaid s4=true -> Facts k 1 ((U3,lin3xu0_state.Carry)::(U4,s4)::us) ->
 Pass (rowsV k 1 false ((U3,lin3xu0_state.Carry)::(U4,s4)::us)).
Proof. intros Ln N O4 F R c Start. exact (lin3xu8_carry.carry_chain n z U3 U4 s4 us R c Kz Ln N O4 F Start). Qed.
Theorem entry_compose8 R Cr w2 us U3 s3 : length us=S z -> lin3xu8_pass.noCarry us=true -> s3<>lin3xu0_state.Carry -> Facts k 1 ((U3,s3)::us) ->
 lin3xs4_parts.RootLaw n0 Cr R -> lin3xs4_parts.SecondLaw n0 Cr w2 -> EntryOK n0 z R (w2::rowsV k 1 false ((U3,s3)::us)).
Proof. intros Ln N N3 F. exact (entry_gen R Cr w2 _ (pass_plain us U3 s3 Ln N N3 F)). Qed.
Theorem entry_carry8 R Cr w2 us U3 U4 s4 : length us=z -> lin3xu8_pass.noCarry us=true -> lin3xu0_arr.okPaid s4=true -> Facts k 1 ((U3,lin3xu0_state.Carry)::(U4,s4)::us) ->
 lin3xs4_parts.RootLaw n0 Cr R -> lin3xs4_parts.SecondLaw n0 Cr w2 -> EntryOK n0 z R (w2::rowsV k 1 false ((U3,lin3xu0_state.Carry)::(U4,s4)::us)).
Proof. intros Ln N O4 F. exact (entry_gen R Cr w2 _ (pass_carry us U3 U4 s4 Ln N O4 F)). Qed.
End Entry.
