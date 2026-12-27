(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low
 e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e232_to_e493_land e239_to_e506_start e246_to_i25_sizes
 e259_to_i38_budget e27_to_e28_merge e27_to_e38_up e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e579_speed
 e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e522_to_e566_weight e547_to_h17_limit e549_to_i12_two e565_to_exv_law e569_to_e597_land e644_to_e648_wide e648_to_x93_return
 e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e713_to_e722_cap e714_to_x04_gap
 e725_space_to_space e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e74_to_e196_spill e774_to_xf2_cut e786_to_v10_fold
 e83_to_e89_tokj ex6u_to_xb1_scan exv_to_exv_rows f02_to_zq_fold f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot i04_to_x47_face
 i12_to_w12_guards i24_to_x05_three m1_to_m2_reent v15_to_x01_empty w12_to_w14_rootg w22_to_xh1_guard.
From L3 Require lin3e777_child lin3v18_second.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation hold := lin3e288_reserve.hold.

Module lin3v18_slot.
Import lin3e573_order lin3e437_six lin3e554_source lin3e41_tow lin3e42_fast lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge lin3e525_tick
 lin3e570_row lin3e93_sweep.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma own_big P b : RegA P -> (0<=b)%Z -> (65*p4 P+4<=Z.of_N (lin3h24_two.ownOf P b))%Z.
Proof.
 intros RA Y0.
 pose proof (lin3e722_cap.og_full P RA) as O. cbv zeta in O.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as Ab.
 unfold lin3h24_two.ownOf. rewrite p4_eq.
 revert Y0 O Ab.
 generalize (lin3e27_merge.OGc (S P) (KR P) true),(4^Z.of_nat P)%Z.
 intros o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
Lemma pair_hold P n (G g:N) y :
 RegA P -> 128<=P -> lin3e722_place.priceA P G -> (65*p4 P+4<=Z.of_N G)%Z -> (0<=y<=AP P)%Z ->
 lin3e723_intro.priceB P g -> lin3e723_intro.residueB P g=3 ->
 lin3i42_link.botOKG P (FE,3) (n,sixGap P,Some (hold P G y),Some g) /\
 lin3i42_link.botG (FE,3) (n,sixGap P,Some (hold P G y),Some g)=(F1,3).
Proof.
 intros RA Big [[G0 G1] Gr] Lo Y Pb Rb.
 pose proof (lin3e714_train.big_price P Big) as B.
 destruct (lin3v15_empty.hold_cap P G y (proj1 RA) ltac:(lia) Y) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res P G y (proj1 RA) ltac:(lia) Y) as Hr.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj (proj1 (proj2 RA)) Rb))].
 split;[lia|]. rewrite Hr. exact Gr.
Qed.
Lemma fee_hold P n (G:N) y :
 RegA P -> 128<=P -> lin3e715_saved.taggedGap (Pnx P) G -> (0<=y<=AP P)%Z ->
 lin3i42_link.botOKG P (FE,3) (n,sixGap P,Some (hold P G y),None) /\
 lin3i42_link.botG (FE,3) (n,sixGap P,Some (hold P G y),None)=(FV,3).
Proof.
 intros RA Big [[G0 G1] Gr] Y.
 pose proof (lin3e714_train.big_price P Big) as B.
 pose proof (lin3f54_fee.next_scale P) as S4.
 assert (Lo:(64*p4 P+4<=Z.of_N G)%Z) by lia.
 destruct (lin3v15_empty.hold_cap P G y (proj1 RA) Lo Y) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res P G y (proj1 RA) Lo Y) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. lia.
 - cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Section Cross.
Variables (d:ldat) (r:Z) (j:nat).
Hypothesis R : RegA (dP d).
Hypothesis D4 : dP d mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
Theorem cross_word y :
 (forall i,1<=i<thirdDate j+2 -> earlyPrice (dP d) (rowPrice d r i)) -> (0<=y<=AP (dP d))%Z ->
 let '(n,G,_,b):=returnFields d r (thirdDate j+2) in
 lin3i42_link.botOKG (dP d) (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b) /\
 lin3i42_link.botG (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b)=(F1,3).
Proof.
 intros Pay Y.
 destruct (lin3i49_form.slot_word d r j R D4 L Pay) as [Ok _].
 rewrite (lin3i49_form.ret_cut d r j 2 ltac:(lia)),(lin3i41_prices.fields_word d r j L) in Ok |- *.
 destruct Ok as (_ & _ & Ga & Pb & _ & Rb).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 assert (Big:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 exact (pair_hold (dP d) _ _ _ y R Big Ga (own_big _ _ R (proj1 Eb)) Y Pb Rb).
Qed.
Theorem cross_none y :
 (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) -> (0<=y<=AP (dP d))%Z ->
 let '(n,G,_,b):=returnFields d r (thirdDate j) in
 lin3i42_link.botOKG (dP d) (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b) /\
 lin3i42_link.botG (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b)=(FV,3).
Proof.
 intros Pay Y.
 destruct (lin3i12_rows.none_bottom d r j R D4 L Pay) as [F T]. rewrite F.
 assert (Big:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 exact (fee_hold (dP d) _ _ y R Big T Y).
Qed.
End Cross.
Lemma odd_phase x : 9<=x -> x mod 2=1 -> exists j,x=thirdDate j \/ x=thirdDate j+2.
Proof.
 intros L O. exists ((x-9)/4). unfold lin3e565_seed.thirdDate.
 pose proof (Nat.div_mod_eq (x-9) 4) as E. pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)) as B.
 pose proof (Nat.div_mod_eq x 2) as E2.
 assert (H:(x-9) mod 4=0 \/ (x-9) mod 4=1 \/ (x-9) mod 4=2 \/ (x-9) mod 4=3) by lia.
 destruct H as [H|[H|[H|H]]];rewrite H in E;lia.
Qed.
Lemma price_nonneg k : 7<=k -> (0<=rowPrice (secondD k) (initialUpper k) (horizonX k))%Z.
Proof.
 intro K. pose proof (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as X.
 destruct (proj1 (lin3e650_second.second_loss k _ (PeanoNat.Nat.lt_le_incl _ _ K) X)) as (D & Pos & L & _ & _).
 pose proof (proj1 (lin3e570_block.price_bounds _ _ _ (lin3e596_link.regular_paid3 k _ 0 ltac:(lia) X L))) as Nonneg.
 exact (Z.le_trans _ _ _ Nonneg (lin3e573_order.row_order _ _ 0 _ D Pos ltac:(lia))).
Qed.
End lin3v18_slot.

Module lin3w18_low.
Import lin3e573_order lin3e41_tow lin3e9_unit lin3e9_inv lin3e227_upper lin3e671_law lin3e83_law lin3f10_guard lin3e38_lvl lin3e437_six
 lin3e554_source lin3e668_law lin3e786_switch lin3e786_test lin3e570_row lin3e659_bound lin3f56_lean lin3e716_iter lin3e665_align lin3e695_turn
 lin3e41_fin lin3e695_edge lin3f58_keep lin3e653_start lin3e725_tag lin3f27_link.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate
 lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma step_mod a b c m : (0<m -> a mod m=c -> b mod m=c -> (4*a-3*b) mod m=c)%Z.
Proof.
 intros M A B. pose proof (Z.div_mod a m ltac:(lia)) as Ea. pose proof (Z.div_mod b m ltac:(lia)) as Eb.
 rewrite A in Ea. rewrite B in Eb. pose proof (Z.mod_pos_bound a m M) as Bd. rewrite A in Bd.
 symmetry. apply (Z.mod_unique_pos _ m (4*(a/m)-3*(b/m)) c Bd). nia.
Qed.
Lemma half_odd x : x mod 2=1 -> S x/2=S (x/2).
Proof.
 intro M. pose proof (Nat.div_mod x 2 ltac:(lia)). pose proof (Nat.div_mod (S x) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia.
Qed.
Lemma aligned_next d r x : lin3e41_tow.LvD d -> 1<=x -> x mod 2=1 -> lin3e695_turn.markedFrom d r x -> lin3e579_age.alignedScan d r (S x).
Proof.
 intros D X M Mk j J. rewrite (half_odd x M) in J.
 assert (H:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (Nat.le_gt_cases j (x/2)) as [A|A];[exact (Mk (S x) j ltac:(lia) A)|].
 replace j with (S (x/2)) by lia. rewrite (lin3e652_bound.adjacent d r (S x) (x/2) D ltac:(lia)).
 replace (S x-1) with x by lia.
 apply step_mod;[apply lin3e9_inv.mZ_pos|exact (Mk (S x) _ ltac:(lia) (le_n _))|exact (Mk x _ (le_n _) (le_n _))].
Qed.
Local Opaque lin3w11_tests.safeT lin3w11_tests.highT lin3w11_tests.zeroT lin3w18_two.over3T.
End lin3w18_low.

Module lin3w54_third.
Import lin3e659_bound lin3e41_tow lin3b2_rle lin3e9_unit lin3e20_zone lin3e227_upper lin3e570_row.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL lin3e671_law.rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Definition thirdSpent k : Prop :=
 let d:=lin3e41_fin.d4K k 0 0 0 in let r:=lin3e566_law.thirdValue k 0 in let y:=lin3e653_start.horizonY k in
 let m:=lin3e565_tail.thirdLength (lin3e653_start.horizonX k) in let P:=lin3e38_lvl.PL k 3 in
 y mod 4=2 /\ S y<m /\ 2*(8*k+64)<=y /\ (lin3e570_row.rowPrice d r y<lin3e227_upper.tollL P)%Z /\ (lin3e570_row.rowPrice d r y<=AP P)%Z /\
 (15*lin3e772_index.chargeAt P (lin3e570_row.rowPrice d r y)<=352*lin3e774_residue.scale P)%Z /\
 (lin3e227_upper.tollL P<=lin3e570_row.rowPrice d r (S y))%Z /\ lin3e659_bound.wideMarker d r (S y)+2<=S y/2 /\ 0<lin3e659_bound.wideMarker d r (m-1).
Section Even.
Variable k:nat.
Hypothesis E : thirdSpent k.
Lemma even_date : lin3e653_start.horizonY k mod 2=0.
Proof.
 destruct E as (M4 & _). pose proof (Nat.div_mod (lin3e653_start.horizonY k) 4 ltac:(lia)) as D.
 pose proof (Nat.div_mod (lin3e653_start.horizonY k) 2 ltac:(lia)) as D2. pose proof (Nat.mod_upper_bound (lin3e653_start.horizonY k) 2 ltac:(lia)). lia.
Qed.
Theorem extra_even : lin3e768_choose.extra k=true.
Proof.
 destruct E as (M4 & J & B & Tl & _). pose proof even_date as Ev.
 unfold lin3e768_choose.extra,lin3e768_choose.missing. cbv zeta.
 rewrite (proj2 (Nat.ltb_lt (lin3e653_start.horizonY k) (lin3e565_tail.thirdLength (lin3e653_start.horizonX k))) ltac:(lia)),(proj2 (Nat.eqb_eq _ _) Ev). change (dP (lin3e41_fin.d4K k 0 0 0)) with (lin3e38_lvl.PL k 3).
 rewrite (proj2 (Z.ltb_lt _ _) Tl). reflexivity.
Qed.
Theorem carry_even : lin3e768_choose.needsCarry k=false.
Proof. destruct E as (M4 & _). unfold lin3e768_choose.needsCarry. rewrite M4. reflexivity. Qed.
End Even.
End lin3w54_third.

Module lin3xd7_spent.
(* Halving an odd number: S y / 2 = y / 2 for even y. *)
Import lin3e573_order lin3e669_align lin3e722_cap lin3e723_intro lin3e41_fin lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow
 lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3f10_guard lin3e659_bound lin3e716_iter lin3e38_lvl lin3e653_start lin3e93_sweep lin3e725_tag
 lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr
 lin3f27_link lin3e767_fund.
Local Opaque lin3e27_geo.lam2 valueAt lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter p4
 lin3e111_marg.BQ.
Lemma half_evenS y : y mod 2=0 -> S y/2=y/2.
Proof. intro E. pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.div_mod (S y) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S y) 2 ltac:(lia)). lia. Qed.
End lin3xd7_spent.

Module lin3xi2_spent.
(* The row guards after row two's extra visit at a date 0 mod 4.  Row two (date S x) with one bare gap in its slot; row three with its limit raised by one. *)
Import lin3e573_order lin3e669_align lin3e722_cap lin3e723_intro lin3e41_fin lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow
 lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3f10_guard lin3e659_bound lin3e716_iter lin3e38_lvl lin3e653_start lin3e93_sweep lin3e725_tag
 lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr
 lin3f27_link lin3e767_fund.
Local Opaque lin3e27_geo.lam2 valueAt lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter p4
 lin3e111_marg.BQ.
Lemma date40 y : y mod 4=0 -> 12<=y -> y=thirdDate (thirdLength y)+3.
Proof. intros E L. unfold thirdDate,thirdLength. pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.div_mod (y-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (y-9) 4 ltac:(lia)). lia. Qed.
End lin3xi2_spent.

Module lin3w36_row.
Import lin3e573_order lin3e657_gap lin3e669_align lin3e565_seed lin3e570_block lin3e722_price lin3e766_roll lin3e41_tow lin3e42_fast lin3e9_unit
 lin3e9_inv lin3e39_inst lin3e227_upper lin3e525_tick lin3f10_guard lin3e707_cost lin3e714_train lin3e105_skel lin3e257_budget lin3e729_slots
 lin3e93_sweep lin3e20_zone lin3f55_rows lin3e570_row lin3e695_drop lin3f26_generic lin3e659_bound lin3e729_caller lin3f56_lean lin3e716_iter
 lin3e318_three lin3e665_align lin3e695_turn lin3e40_w4 lin3e695_edge lin3f58_keep lin3f57_rear lin3e725_tag lin3f40_pay lin3f27_link lin3f54_fee.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund returnFields rowGrow
 midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition crossOf d r x : lin3e257_budget.fields :=
 let '(n,G,_,b):=returnFields d r x in (S n,sixGap (dP d),Some (hold (dP d) G (rowPrice d r x)),b).
Local Transparent lin3e573_order.valueAt lin3e570_row.rowPrice.
Lemma cross_shape d r x b U :
 let P:=dP d in let y:=rowPrice d r x in (y<=AP P)%Z -> forall n G,
 lin3e766_turn.spareRear d y G (runsB P b U)=
 trailRuns [gapAt d r (S x) (x/2)] (lin3e729_slots.slotRuns P (S n,sixGap P,Some (hold P G y),b) U).
Proof.
 intros P y Cap n G. subst P y. unfold lin3e766_turn.spareRear. cbv zeta. rewrite (proj2 (Z.leb_le _ _) Cap).
 unfold lin3e766_place.crossedRear,lin3e766_place.crossed,lin3e729_slots.slotRuns,hold,lin3e288_reserve.hold. cbv zeta.
 cbn [runsZ]. rewrite (lin3v18_second.price_gap d r x). reflexivity.
Qed.
Theorem retry_low d r x m U :
 x<m -> x mod 2=1 -> (rowPrice d r x<tollL (dP d))%Z -> (rowPrice d r x<=AP (dP d))%Z ->
 (S x<m -> lin3v18_second.layerOK d r (S x) (x/2)) ->
 lin3e766_view.retryRow d r x m U=lin3f27_link.rowRuns d r (S x) m (crossOf d r x) U.
Proof.
 intros J Od Cheap Cap Lay.
 unfold lin3e766_view.retryRow,lin3e766_roll.returnedRuns,crossOf. cbv zeta.
 rewrite (proj2 (Nat.ltb_lt x m) J),(proj2 (Z.ltb_lt _ _) Cheap). cbn [andb].
 destruct (returnFields d r x) as [[[n G] a] b].
 rewrite (cross_shape d r x b U Cap n G). unfold lin3f27_link.rowRuns.
 rewrite (lin3w18_low.half_odd x Od).
 exact (lin3v18_second.after_snoc d r x (x/2) m _ ltac:(lia) Lay).
Qed.
Local Opaque lin3e573_order.valueAt lin3e570_row.rowPrice.
Section Row.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis R : RegA (dP d).
Hypothesis A : lin3e725_tag.plainRow d r.
Hypothesis M : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Lm : dlam d=lamT i.
Hypothesis Rp : lin3e318_three.rapid d.
Hypothesis Ln : linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r x.
Hypothesis Hr : ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z.
Hypothesis Du : lin3e665_align.durable d r (S x).
Hypothesis X9 : 9<=x.
Hypothesis Od : x mod 2=1.
Hypothesis J : S x<m.
Hypothesis Fund : forall a,a<x -> lin3e570_row.rowFund d r a.
Hypothesis Cap : (rowPrice d r x<=AP (dP d))%Z.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Hypothesis Toll : (tollL (dP d)<=rowPrice d r (S x))%Z.
Hypothesis H0 : wideMarker d r (S x)+2<=S x/2.
Hypothesis Last : 0<wideMarker d r (m-1).
Lemma price0 : (0<=rowPrice d r x)%Z.
Proof.
 pose proof (proj1 A) as V. pose proof (Nat.Div0.mul_div_le x 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(lia))).
Qed.
Lemma early_all : forall a,1<=a<x -> earlyPrice (dP d) (rowPrice d r a).
Proof.
 intros a I. destruct (lin3e570_block.price_bounds _ _ _ (Fund a ltac:(lia))) as [L0 U0].
 split;[exact L0|]. split;[lia|].
 exact (lin3e725_tag.plain_digit d r a (a/2) A ltac:(pose proof (Nat.Div0.mul_div_le a 2);lia)).
Qed.
Theorem low_keep : lin3f57_rear.shortKeep d r (S x) (m-S x) /\ lin3f26_generic.row_guards d r (S x) (S x/2) (m-S x) /\
 lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1).
Proof.
 pose proof (proj1 A) as V.
 pose proof (lin3w18_low.aligned_next d r x (proj1 V) ltac:(lia) Od Mk) as Al.
 pose proof (lin3e695_turn.marked_later d r (S x) (proj1 V) Hr Al) as Mk1.
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (Half:S x/2<=S x) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (Mf:forall a,a<m-S x -> 0<wideMarker d r (S x+a) /\ wideMarker d r (S x+a)+2<=lin3e716_iter.savedCount d r (S x) (S x/2) a).
 { refine (lin3f58_keep.markers_from_last d r (S x) (m-S x) i V Lm (lin3i49_form.retreat_two i) Fo H0 _).
   intros _. replace (S x+(m-S x)-1) with (m-1) by (clear - Hr J X9;lia). exact Last. }
 split;[exact (conj (ex_intro _ i Lm) (conj Du (conj Fi (conj Fo (conj Mk1 Mf)))))|]. split.
 - intros a T. cbv zeta. destruct (Mf a T) as (P0 & P2). split;[exact P0|]. split;[exact P2|].
   split;[exact (lin3e716_iter.keep_later d r (S x) (S x/2) i V Lm Rp Du Half Fi Fo Mk1 a)|].
   destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r. apply lin3e725_tag.tags_before;[exact A|rewrite (lin3w18_low.half_odd x Od);pose proof (Nat.Div0.mul_div_le x 2);lia|].
     intros j Hj. rewrite (lin3w18_low.half_odd x Od) in Hj.
     refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (lin3e573_order.valueAt d r x (x/2)).
     assert (Hx2:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
     exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx2 (le_n _) ltac:(lia)).
   + replace (S x+S a) with (S (S x+a)) by lia. exact (lin3e725_tag.emitted_tags d r (S x+a) A).
 - destruct (m-S x) as [|t] eqn:E;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. clear - E Hr J X9;lia.
Qed.
Theorem cross_fee j : x=thirdDate j ->
 exists n G,returnFields d r x=(n,G,None,None) /\ crossOf d r x=(S n,sixGap (dP d),Some (hold (dP d) G (rowPrice d r x)),None) /\
  lin3f54_fee.feeOK2 (dP d) (hold (dP d) G (rowPrice d r x)).
Proof.
 intro E. pose proof early_all as Pay. pose proof price0 as Y0.
 pose proof (proj1 (proj2 A)) as D4. assert (L2:(2<=dlam d)%Z) by (rewrite Lm;apply lin3e40_w4.lamT_ge).
 destruct (lin3i12_rows.none_bottom d r j R D4 L2 ltac:(rewrite <-E;exact Pay)) as [F T]. rewrite <-E in F.
 pose proof (proj1 (proj1 R)) as Sz.
 pose proof (big_price (dP d) ltac:(lia)) as Bp. pose proof (lin3f54_fee.next_scale (dP d)) as S4.
 do 2 eexists. split;[exact F|]. unfold crossOf. rewrite F. split;[reflexivity|].
 destruct T as [[G0 G1] Gr]. set (G:=lin3e566_stream.rowGap d r j) in *.
 assert (Lo:(64*p4 (dP d)+4<=Z.of_N G)%Z) by (clear - Bp G G0 S4;lia).
 destruct (lin3v15_empty.hold_cap (dP d) G _ (proj1 R) Lo (conj Y0 Cap)) as [_ [K0 K1]].
 pose proof (lin3v15_empty.hold_res (dP d) G _ (proj1 R) Lo (conj Y0 Cap)) as Kr.
 split;[|split;[lia|]].
 - intros q Q. pose proof (lin3e707_cost.small_cost (dP d) q ltac:(clear - Sz;lia) ltac:(unfold limit in Q;(clear - Q;lia))). clear - Bp G G0 H K0 S4;lia.
 - unfold lin3e105_skel.rN in *. rewrite Kr. exact Gr.
Qed.
Theorem cross_pair j : x=thirdDate j+2 -> lin3w07_rowp.pairSlot (dP d) (crossOf d r x).
Proof.
 intro E. pose proof early_all as Pay. pose proof price0 as Y0.
 pose proof (proj1 (proj2 A)) as D4. assert (L2:(2<=dlam d)%Z) by (rewrite Lm;apply lin3e40_w4.lamT_ge).
 pose proof (lin3v18_slot.cross_word d r j R D4 L2 _ ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as H.
 rewrite <-E in H. unfold crossOf. destruct (returnFields d r x) as [[[n G] a] [b|]].
 - destruct H as [(_ & _ & Pr) _]. do 3 eexists. split;[reflexivity|exact Pr].
 - destruct H as [_ H]. exfalso. cbn [lin3i42_link.botG fst snd] in H. discriminate H.
Qed.
Lemma odd_kind : exists j,x=thirdDate j \/ x=thirdDate j+2.
Proof. exact (lin3v18_slot.odd_phase x X9 Od). Qed.
Theorem cross_guard mg fr lo hi :
 rOK mg -> rOK (mg+2) -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx (dP d)+37)<=lo -> hi+rowGrow d r (S x) m+3<=limit (dP d) ->
 lin3w07_rowp.rowGuard3 mg d r (S x) m (crossOf d r x) fr lo hi.
Proof.
 intros R0 R2 L64 Lo Hi. destruct low_keep as (Kp & Gd & Sv).
 destruct (lin3f56_lean.lean_triple d r (S x) A Rp ltac:(clear - X9;lia) Cl) as (Hp & Hm & He).
 pose proof (proj1 (proj1 R)) as Sz.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) A) as Tg. replace (S (m-1)) with m in Tg by (clear - Hr J X9;lia).
 assert (Nv:afterGaps fr (wideMarker d r (m-1))<>FV) by (destruct (wideMarker d r (m-1));[inversion Last|destruct fr;discriminate]).
 destruct odd_kind as (j & [E|E]).
 - left. unfold lin3f55_rows.rowGuard2. cbv zeta. rewrite Sv.
   split;[exact R0|]. split;[exact R2|]. split;[lia|]. split;[exact Ln|]. split;[intros _;exact (conj Hp (conj Hm He))|].
   split;[exact Gd|]. split;[exact Tg|]. split;[intros _;exact Nv|]. split.
   + destruct (cross_fee j E) as (n & G & _ & Ec & Fo). rewrite Ec.
     destruct (m-S x) as [|t] eqn:Et;[(clear - Et Hr J;lia)|]. cbn [midFront].
     split;[discriminate|]. split;[reflexivity|exact Fo].
   + split;[exact L64|]. split;[clear -Lo;lia|exact Hi].
 - right. unfold lin3w07_rowp.rowGuardP. cbv zeta. rewrite Sv.
   split;[exact R0|]. split;[exact R2|]. split;[lia|]. split;[exact Ln|]. split;[(clear - Hr J;lia)|].
   split;[exact Hp|]. split;[exact Hm|]. split;[exact He|]. split;[exact Gd|]. split;[exact Tg|]. split;[exact Nv|].
   split;[exact (cross_pair j E)|]. split;[exact L64|]. split;[clear -Lo;lia|exact Hi].
Qed.
Local Transparent lin3f27_link.rowFront lin3f27_link.rowGrow.
Theorem cross_front fr : lin3f27_link.rowFront d r (S x) m (crossOf d r x) fr=(if x mod 4 =? 1 then FV else F1).
Proof.
 unfold lin3f27_link.rowFront. destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [midFront].
 destruct odd_kind as (j & [E|E]).
 - destruct (cross_fee j E) as (n & G & _ & Ec & _). rewrite Ec.
   replace (x mod 4) with 1. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j) with (1+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   reflexivity.
 - destruct (cross_pair j E) as (n & y & g & Ec & _). rewrite Ec.
   replace (x mod 4) with 3. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j+2) with (3+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   reflexivity.
Qed.
Theorem low_runs U : (rowPrice d r x<tollL (dP d))%Z ->
 lin3e766_view.retryRow d r x m U=lin3f27_link.rowRuns d r (S x) m (crossOf d r x) U.
Proof.
 intro Cheap. apply (retry_low d r x m U ltac:(lia) Od Cheap Cap). intros _. left. rewrite <-(lin3w18_low.half_odd x Od). exact H0.
Qed.
End Row.
End lin3w36_row.

Module lin3xe2_row.
(* An unpaid row at an odd date, any row index, in the regular guard form (freeAt).
   oddRow collects the numbers of the row (nothing in it names a row index); ready collects what the row descriptor must satisfy.
   low_free: guard and exit front; ready_third: row three is ready. *)
Import lin3e573_order lin3e657_gap lin3e669_align lin3e565_seed lin3e570_block lin3e722_price lin3e766_roll lin3e41_tow lin3e42_fast lin3e9_unit
 lin3e9_inv lin3e39_inst lin3e227_upper lin3e525_tick lin3f10_guard lin3e707_cost lin3e714_train lin3e105_skel lin3e257_budget lin3e729_slots
 lin3e93_sweep lin3e20_zone lin3f55_rows lin3e570_row lin3e695_drop lin3f26_generic lin3e659_bound lin3e729_caller lin3f56_lean lin3e716_iter
 lin3e318_three lin3e665_align lin3e695_turn lin3e40_w4 lin3e695_edge lin3f58_keep lin3f57_rear lin3e725_tag lin3f40_pay lin3f27_link lin3f54_fee.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund returnFields rowGrow
 midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition oddRow d r x m : Prop :=
 x mod 2=1 /\ S x<m /\ (rowPrice d r x<=AP (dP d))%Z /\ (rowPrice d r x<tollL (dP d))%Z /\
 (tollL (dP d)<=rowPrice d r (S x))%Z /\ wideMarker d r (S x)+2<=S x/2 /\ 0<wideMarker d r (m-1).
Definition ready d r x i : Prop :=
 RegA (dP d) /\ lin3e725_tag.plainRow d r /\ (4*dM d<=4^Z.of_nat (dP d))%Z /\ dlam d=lamT i /\ lin3e318_three.rapid d /\ linedUp d /\
 lin3e695_turn.markedFrom d r x /\ ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z /\ 9<=x /\ (forall a,a<x -> lin3e570_row.rowFund d r a) /\ lin3f56_lean.clearOK d r (S x).
Definition lowOf d r x m : lin3f27_fold.rowD := (d,r,S x,m,crossOf d r x).
Definition lowFront (x:nat) : lin3f27_link.front := if x mod 4 =? 1 then FV else F1.
Section Low.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis G : ready d r x i.
Hypothesis O : oddRow d r x m.
Lemma ready_durable : lin3e665_align.durable d r (S x).
Proof.
 destruct G as (_ & A & _ & _ & _ & Ln & Mk & Hr & X9 & _). destruct O as (Od & _).
 exact (lin3e665_align.later_aligned d r (S x) (proj1 (proj1 A)) (proj1 Ln) Hr (lin3w18_low.aligned_next d r x (proj1 (proj1 A)) ltac:(lia) Od Mk)).
Qed.
Local Ltac feed := first [eassumption|exact ready_durable].
Local Ltac open := pose proof ready_durable as Du;pose proof G as G';destruct G' as (R & A & M & Lm & Rp & Ln & Mk & Hr & X9 & Fu & Cl);pose proof O as O';destruct O' as (Od & J & Cap & Ch & Toll & H0 & Last).
Theorem low_runs U : lin3e766_view.retryRow d r x m U=lin3f27_link.rowRuns d r (S x) m (crossOf d r x) U.
Proof. open. eapply lin3w36_row.low_runs;feed. Qed.
Lemma low_early : forall a,1<=a<x -> earlyPrice (dP d) (rowPrice d r a).
Proof. open. eapply lin3w36_row.early_all;feed. Qed.
Lemma low_slot : lin3i42_link.botOKG (dP d) (lin3f27_link.FE,3) (crossOf d r x) /\ lin3i42_link.botG (lin3f27_link.FE,3) (crossOf d r x)=(lowFront x,3).
Proof.
 pose proof low_early as Pay. open.
 assert (Y0:(0<=rowPrice d r x)%Z) by (eapply lin3w36_row.price0;feed).
 assert (L2:(2<=dlam d)%Z) by (rewrite Lm;apply lin3e40_w4.lamT_ge).
 pose proof (proj1 (proj2 A)) as D4.
 destruct (lin3v18_slot.odd_phase x X9 Od) as (j & [E|E]).
 - pose proof (lin3v18_slot.cross_none d r j R D4 L2 (rowPrice d r x) ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as H.
   unfold lowFront. replace (x mod 4) with 1. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j) with (1+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   rewrite <-E in H. unfold lin3w36_row.crossOf. destruct (returnFields d r x) as [[[n g] a] b]. exact H.
 - pose proof (lin3v18_slot.cross_word d r j R D4 L2 (rowPrice d r x) ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as H.
   unfold lowFront. replace (x mod 4) with 3. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j+2) with (3+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   rewrite <-E in H. unfold lin3w36_row.crossOf. destruct (returnFields d r x) as [[[n g] a] b]. exact H.
Qed.
Theorem low_free mg fr : rOK mg -> rOK (mg+1) -> freeAt mg (lowOf d r x m) (fr,3) (lowFront x,3).
Proof.
 intros R0 R1. destruct low_slot as (Bg & Fb). open.
 assert (Kp:lin3f57_rear.shortKeep d r (S x) (m-S x) /\ lin3f26_generic.row_guards d r (S x) (S x/2) (m-S x) /\
  lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)) by (eapply lin3w36_row.low_keep;feed).
 destruct Kp as (_ & Gd & Sv).
 destruct (lin3f56_lean.lean_triple d r (S x) A Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof (proj1 (proj1 R)) as Sz.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) A) as Tg. replace (S (m-1)) with m in Tg by lia.
 assert (Rk:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Ln (conj Hp (conj Hm He)))]).
 unfold lin3w12_guards.freeAt,lowOf.
 refine (lin3w03_size.cut_gen mg d r (S x) m _ fr _ J Bg Fb
   (fun lo hi Lo Hi=>proj1 (lin3i49_form.guard_form mg d r (S x) m _ fr lo hi R0 R1 J Rk _ _ _ Bg Lo Hi))).
 - intros a T. destruct (Gd a T) as (P0 & P2 & KK & TT). split;[exact P0|]. split;[exact KK|]. split;[exact TT|left;exact P2].
 - rewrite Sv. exact Tg.
 - rewrite Sv. exact Last.
Qed.
End Low.
End lin3xe2_row.

Module lin3xe2_rows.
(* The rows of a level with the row index a variable.
   rowX d r u m = the row as the machine leaves it, whether its price is paid, its deadline is met, or it is unpaid at an odd date.
   upRows k n = rows four, five, ... (n of them); row3 = row three (it may also be unpaid at an even date, lin3w54_third.thirdSpent).
   Any number of the rows may be unpaid at the same time.  Every statement about the list is an induction over the rows. *)
Import Arith List ZArith NArith Lia Bool Individual62 ES_v3 lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper
 lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row ListNotations.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund
 lin3e729_caller.returnFields lin3e653_find.limitAt.
Local Notation d3 k := (d4K k 0 0 0).
Local Notation r3 k := (thirdValue k 0).
Local Notation m3 k := (thirdLength (horizonX k)).
Definition md k i : nat := match i with 0 => thirdLength (horizonY k) | S j => indexAge k j end.
Definition ud k i : nat := limitAt (profile k i) (amount k i) (md k i).
Definition isLow d r u m : bool := ((u<?m)%nat && (rowPrice d r u<?tollL (dP d))%Z)%bool.
Definition rowX d r u m : rowD := if isLow d r u m then lin3xe2_row.lowOf d r u m else lin3f34_rows.rowOf d r u m.
Definition okRow d r u m i : Prop := isLow d r u m=true -> lin3xe2_row.ready d r u i /\ lin3xe2_row.oddRow d r u m.
Definition rowP k i : rowD := rowX (profile k i) (amount k i) (ud k i) (md k i).
Definition row3 k : rowD := if lin3e768_choose.extra k then lin3f34_rows.paidRow k else rowX (d3 k) (r3 k) (horizonY k) (m3 k).
Definition okThird k : Prop := lin3w54_third.thirdSpent k \/ (lin3e768_choose.extra k=false /\ okRow (d3 k) (r3 k) (horizonY k) (m3 k) 2).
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
Lemma grow_app a b : rowsGrow (a++b)=rowsGrow a+rowsGrow b.
Proof. induction a as [|[[[[d r] u] m] v] a IH];[reflexivity|]. cbn [app lin3f27_fold.rowsGrow]. rewrite IH. lia. Qed.
End lin3xe2_rows.

Module lin3xf4_cut.
(* One row left unpaid at an even first date.
   spent_visit: when the price is below the toll and in the train band (15*charge <= 352*4^P), at an even date with a fee slot, the visit sells the gap
   and lowers the fee (lin3e774_walk.train_walk), and leaves the row ready for the next date. *)
Import Individual62 lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e570_ready lin3e525_tick
 lin3e569_track lin3e570_row lin3e664_prefix lin3e664_head lin3e665_align lin3e672_lean lin3e675_zero lin3e659_bound lin3e716_rear lin3e716_iter
 lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn lin3e9_unit lin3e9_inv.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation rapid := lin3e318_three.rapid.
Local Notation routesTo := lin3w09_cut.routesTo.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation residue d := (((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z).
Local Notation tollL := lin3e227_upper.tollL.
Local Notation trainPrice := lin3e774_inside.trainPrice.
Local Notation MRof := lin3e34_tr.MRof.
Lemma half_even y : y mod 2=0 -> S y/2=y/2.
Proof. intro E. pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.div_mod (S y) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S y) 2 ltac:(lia)). lia. Qed.
Lemma marked_even d r x : x mod 2=0 -> markedFrom d r x -> markedFrom d r (S x).
Proof. intros E M v j Hv Hj. rewrite (half_even x E) in Hj. exact (M v j ltac:(lia) Hj). Qed.
(* the slot after one spent visit: the gap is sold for the fee word, the fee is lowered *)
Definition spendSlot (d:ldat) (y:Z) (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(n,_,a,_):=v in
 (n,Z.to_N ((128*4^Z.of_nat (dP d)+1)*y+lin3e27_merge.OGc (S (dP d)) (lin3e9_unit.KR (dP d)) true),None,
  match a with Some g => Some (Z.to_N (Z.of_N g-4-MRof (dP d) y)) | None => None end).
Definition spentOf (d:ldat) (r:Z) (x:nat) : lin3e257_budget.fields := spendSlot d (rowPrice d r x) (lin3e729_caller.returnFields d r x).
(* first date x: the fee slot is there, the price is in the train band, below the toll, and the fee covers it *)
Definition paidOnce (d:ldat) (r:Z) (x h q:nat) : Prop := exists g,
 lin3i38_kept.cutFields d r h q=(S (thirdDate h/2),lin3e525_tick.sixGap (dP d),Some g,None) /\
 trainPrice d (rowPrice d r x) /\ (rowPrice d r x<tollL (dP d))%Z /\ (MRof (dP d) (rowPrice d r x)<=Z.of_N g-4)%Z.
Theorem spent_visit d r x z R j g :
 viable d r -> rapid d -> durable d r x -> markedFrom d r x -> 0<x -> x mod 2=0 ->
 trainPrice d (rowPrice d r x) -> (rowPrice d r x<tollL (dP d))%Z -> (MRof (dP d) (rowPrice d r x)<=Z.of_N g-4)%Z ->
 present d r x z -> visible z=(j,lin3e525_tick.sixGap (dP d),Some g,None) ->
 exists w,walks (dP d) (rowIn d r x) z R w (runsZ (Pnx (dP d)) (List.tl z) R) /\
  kept d r (S x) (S x/2) (runsZ (Pnx (dP d)) (List.tl z) R) w
   (slotRuns (dP d) (spendSlot d (rowPrice d r x) (visible z)) (runsZ (Pnx (dP d)) (List.tl z) R)).
Proof.
 intros V Rap Du Mk X0 Ev Band Lt Room Z0 View. set (T:=runsZ (Pnx (dP d)) (List.tl z) R).
 pose proof (proj2 Z0) as Stock. unfold lin3e558_quiet.stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj1 (proj2 Stock)).
 pose proof (lin3e732_parent.clock_keep d r x z R Z0) as Old. rewrite View in Old. fold T in Old.
 pose proof (lin3e774_walk.train_walk d r x z g T V Du Mk Z0 Band W Room) as Act. cbv zeta in Act.
 assert (Eq:runsZ (dP d) z R=runsZ (dP d) [(lin3e594_prefix.passGaps d r x (x/2)++[lin3e525_tick.sixGap (dP d)],Some g,None)] T).
 { rewrite (proj2 Old). cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 rewrite View,(half_even x Ev). eexists. split;[exact (lin3v09_root.walk_tail (dP d) _ z R _ T _ T Eq Act)|]. split.
 - destruct (lin3e664_prefix.usable d r x V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r x) (x/2)) as [J|J].
   + pose proof (proj1 (lin3e695_edge.first_iff d r x V Rap) (or_introl J)) as B. change (tollL (dP d)<=rowPrice d r x)%Z in B. lia.
   + replace (x/2) with (wideMarker d r x) by lia. exact Good.
 - cbn [runsZ]. rewrite lin3e323_base.split_trail. unfold lin3e767_walk.spentSlot,spendSlot. reflexivity.
Qed.
Theorem spent_rowK A d r i m h q R t c :
 let x:=thirdDate h+q in
 visitsV (dP d) (rowIn d r) m A ->
 q<=3 -> (forall v,thirdDate h<=v<x -> rowFund d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> residue d -> durable d r x -> durable d r (S x) -> x mod 2=0 -> S x<m ->
 paidOnce d r x h q -> (tollL (dP d)<=rowPrice d r (S x))%Z -> fitsRow d r (S x) (S x/2) -> forced d r (S x) -> markedFrom d r x ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r (S x) (S x/2) (m-S x) (slotRuns (dP d) (spentOf d r x) (runsZ (Pnx (dP d)) t R))).
Proof.
 intros x V Hq Fu Vi L Ra Li Hr Du Du1 Od Hm Cap Tl Fi Fo Mk (z & O & Start).
 destruct O as (Pz & Ez & Et).
 destruct (lin3i38_kept.risesK d r (thirdDate h) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold x in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R x w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|].
     unfold x. rewrite Nat.add_0_r. exact Start.
   - destruct (proj1 (proj2 V) R (thirdDate h) z c (S q) false 0 w ltac:(fold x;lia) ltac:(lia) Start Act) as (c1 & Run & Next).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Next]. }
 destruct Mid as (c1 & Run1 & Start1).
 assert (X0:0<x) by (unfold x,thirdDate;lia).
 destruct Cap as (g & Efs & Band & Lt & Room). fold x in Band,Lt,Room.
 destruct (spent_visit d r x w R (S (thirdDate h/2)) g Vi Ra Du Mk X0 Od Band Lt Room Pw (eq_trans Vw Efs)) as (w2 & Act2 & Kp2).
 destruct V as (F & Flat & Walk).
 destruct (Walk R x _ _ _ _ (Nat.lt_le_incl _ _ Hm) Start1 Act2) as (c2 & Run2 & Start2).
 assert (Es:spendSlot d (rowPrice d r x) (visible w)=spentOf d r x).
 { rewrite Vw. unfold spentOf. unfold x at 3. rewrite (lin3i49_form.ret_cut d r h q ltac:(lia)). reflexivity. }
 rewrite Es,Tw,Et in Kp2. rewrite Tw,Et in Start2.
 pose proof (marked_even d r x Od Mk) as Mk1.
 pose proof (keep_later d r (S x) (S x/2) i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo Mk1) as Next.
 remember (m-S x-1) as s eqn:Es1. assert (Em:m=S x+S s) by (clear - Es1 Hm;lia). clear Es1. subst m.
 destruct (lin3i38_kept.run_keptP A d r (S x) (S x/2) _ w2 c2 _ (S x+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & Kp).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|]. split;[exact End|].
 replace (S x+S s-1) with (S x+s) by (clear;lia). replace (S x+S s-S x) with (S s) by (clear;lia). exact Kp.
Qed.
Inductive cutsU : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| cu_spent P g d r l h h1 m mA i q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> residue d ->
   durable d r (thirdDate h1+q) -> durable d r (S (thirdDate h1+q)) -> (thirdDate h1+q) mod 2=0 ->
   S (thirdDate h1+q)<m -> m<=mA ->
   paidOnce d r (thirdDate h1+q) h1 q -> (tollL (dP d)<=rowPrice d r (S (thirdDate h1+q)))%Z -> fitsRow d r (S (thirdDate h1+q)) (S (thirdDate h1+q)/2) ->
   forced d r (S (thirdDate h1+q)) -> markedFrom d r (thirdDate h1+q) ->
   cutsU P g ((d,r)::l) h m mA ((d,r,S (thirdDate h1+q),m,spentOf d r (thirdDate h1+q))::ws).
Theorem spent_bottomL d r l P g h m mA ws A R t c :
 cutsU P g ((d,r)::l) h m mA ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V S0.
 inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Tl Fi Fo Mk];subst.
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (lin3w09_cut.cascadeL l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (spent_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Cap Tl Fi Fo Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 set (x:=thirdDate h1+q) in *. assert (X0:1<=x) by (unfold x,thirdDate;clear;lia).
 exists (S x),(spentOf d r x),ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo
  (marked_even d r x Od Mk)).
Qed.
End lin3xf4_cut.
