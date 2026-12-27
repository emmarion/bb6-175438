(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e224_to_e483_uniform e229_to_e302_slope e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes
 e259_to_i38_budget e267_to_e581_range e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e307_to_xi2_seed e30_to_e40_chk e313_to_e593_input
 e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e437_to_e566_core
 e445_to_i49_final e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e534_to_e575_words
 e547_to_h17_limit e549_to_i12_two e565_to_exv_law e569_to_e597_land e570_to_e617_path e575_gate_to_gate e577_block_to_depth e585_to_e684_depth
 e586_to_e762_edge e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e714_to_x04_gap
 e732_to_v12_mid e734_to_x03_tape e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e764_to_xy4_read e774_to_xu8_good e774_to_xy4_slot2
 e786_to_v10_fold e83_to_e89_tokj ex4_to_xv5_root exv_to_exv_rows exv_to_yb1_paid f17_to_h93_rows i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact
 i04_to_v06_grow i04_to_x47_face i12_to_w12_guards i47_to_v14_pinchs m1_to_m2_reent v06_to_v06_dates v15_to_x01_empty v18_to_w43_level v18_to_xf4_cut
 w12_to_w14_rootg w22_to_xh1_guard w27_to_xt0_tall w41_to_xt3_two w41_to_xt7_root xe2_to_xs4_rows xi2_to_xt2_prod xi2_to_xu0_walk xs7_to_xw4_visit.
From L3 Require lin3e768_hit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e772_hit.
Import lin3e35_kap lin3e35_hcr lin3e38_sz lin3e41_tow lin3e229_hit.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.AP lin3e9_unit.KR.
Definition hitBand P x := 0<=x /\ 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P.
Theorem hit_margin P b c x :
 RegSz P -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P ->
 b<=x -> hitBand P x ->
 0<=hitY P b c x /\
 15*hitY P b c x+15<=44*4^Z.of_nat (2*S P+2).
Proof.
 intros Sz B BM C CM D [L H].
 replace (4^Z.of_nat (2*S P+2)) with (256*(4^Z.of_nat P)^2).
 2:{ change 256 with (4^4). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia. }
 pose proof (pow4_L P) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (LpN_lin P). pose proof (proj1 Sz).
 unfold hitY. set (X:=4^Z.of_nat P) in *.
 assert (I:0<32*X-15*Z.of_nat P-26-b-4*c<128*X) by lia.
 assert (Z0:0<=X) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ X Z0 (ltac:(lia):60*(x-b)<=352*X-240)).
 split;(first [clear - B BM D H I X; nia | clear - BM D I X; nia | clear - B H I X; nia | nia]).
Qed.
Import lin3e20_zone lin3e38_lvl lin3e550_first lin3e514_deficit lin3e565_tail lin3e40_w4 lin3e566_law lin3e570_block lin3e574_hit lin3e575_gate
 lin3e575_fit lin3e575_land lin3e575_ages lin3e597_cut lin3e597_fund lin3e597_frozen lin3e570_row lin3e41_fin lin3e597_land lin3e288_class
 lin3e768_hit lin3e769_ready lin3e772_ready.
Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue
 lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save
 lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
Theorem margin_slot k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 h+3=y -> y<thirdLength x -> h mod 4=1 ->
 (highPrice k (S h)<=highPrice k (h+3))%Z -> hitBand (Pnx (upstairs k)) (highPrice k (h+3)) ->
 slotReady (Pnx (upstairs k)) (highPrice k (h+3)) (highFee k h).
Proof.
 intros K X Y H J U D Band.
 assert (A:forall u,u<y -> (0<=highPrice k u /\ 4*highPrice k u<=4^Z.of_nat (Pnx (upstairs k)))%Z).
 { intros u T. destruct (price_bounds _ _ _ (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) T))
     as [F B]. split;[exact F|].
   pose proof (max_width (d4K k 0 0 0) (lvg4_K k ltac:(lia))) as M.
   change (4*rowPrice (d4K k 0 0 0) (thirdValue k 0) u<=4^Z.of_nat (dP (d4K k 0 0 0)))%Z. lia. }
 destruct (A (S h) ltac:(lia)) as [F1 U1].
 destruct (A (S (S h)) ltac:(lia)) as [F2 U2].
 pose proof (hit_margin (Pnx (upstairs k)) _ _ _ (regPL k 3 ltac:(lia)) F1 U1 F2 U2 D Band) as G.
 rewrite <-(last_closed k x y h K X Y H) in G.
 destruct G as [L B].
 assert (W:acceptsFrozen (size4 k) (highHit k h)).
 { rewrite (last_closed k x y h K X Y H) in L |- *.
   destruct (regular_shared4 k x h K X ltac:(lia) U) as (a & b & j & J0 & V & T).
   rewrite V,T in L |- *. exact (regular_frozen k a b j (highPrice k (h+3)) K J0 L). }
 exact (margin_ready (size4 k) (highHit k h) L B W).
Qed.
End lin3e772_hit.

Module lin3e772_gates.
Import lin3e20_zone lin3e41_tow lin3e550_first lin3e570_row lin3e572_step lin3e230_cost lin3e565_seed lin3e570_block lin3e437_six lin3e597_fund
 lin3e597_cut lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e573_guard lin3e572_depth lin3e577_block lin3e597_link lin3e566_stream
 lin3e566_core lin3e570_slots lin3e514_deficit lin3e768_prior lin3e769_ready lin3e772_hit.
Local Opaque lin3e584_row.profile lin3e584_plan.amount rowPrice rowGap feeAt Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow
 N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc
 lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Lemma margin_gates k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 let h:=thirdLength y in let t:=thirdDate h in
 6<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x -> y=t+3 ->
 (dM d<rowPrice d r y)%Z -> hitBand (dP d) (rowPrice d r y) ->
 slotReady (dP d) (rowPrice d r y) (feeAt d r t) /\
 (0<=thirdGap (dP d) (savedAt d r t (rowGap d r h)))%Z.
Proof.
 intros d r h t K X Y J E Excess Band.
 destruct (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 assert (A:widePaid d r h) by exact (Pay _ (le_n _)).
 assert (D:t=localDate (S h)) by apply date_three.
 assert (F:threePaid d r h).
 { intros i I. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) ltac:(lia)). }
 assert (Pos:(0<=rowPrice d r y)%Z) by exact (proj1 Band).
 assert (Eq:y=localDate (S h)+3) by lia.
 destruct (extend_ready d r h Size A F ltac:(rewrite <-Eq;exact Pos)) as [Ready Room].
 split.
 - assert (U:t mod 4=1).
   { unfold t,thirdDate. rewrite Nat.add_mod by lia.
     replace (4*h) with (h*4) by lia. rewrite Nat.mod_mul by lia. reflexivity. }
   assert (Less:(rowPrice d r (S t)<=rowPrice d r y)%Z).
   { exact (Z.le_trans _ _ _ (proj2 (price_bounds d r (S t) (F (S t) ltac:(lia)))) (Z.lt_le_incl _ _ Excess)). }
   rewrite E in Band,Less |- *.
   change (hitBand (Pnx (upstairs k)) (rowPrice (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (t+3))) in Band.
   change (slotReady (Pnx (upstairs k)) (rowPrice (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (t+3))
     (feeAt (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) t)).
   unfold r,d in Less. cbv beta iota zeta delta [thirdData desc base] in Less.
   rewrite (start_regular k x ltac:(lia) X) in Band,Less |- *.
   exact (margin_slot k x y t K X Y (eq_sym E) J U Less Band).
 - rewrite D. exact Room.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
End lin3e772_gates.

Module lin3e774_thirdrow.
Import lin3e221_loop lin3r_rules lin3e227_upper lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay
 lin3e642_call lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source
 lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock
 lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner lin3e617_path lin3e768_prior lin3e766_base lin3e772_hit lin3e772_gates lin3e774_resume
 lin3e774_inside lin3e772_index.
Local Opaque profile amount lin3e695_turn.firstTest lin3e766_roll.retryTest lin3e766_view.retryRow lin3e771_resume.afterExtra.
Definition trainPair k :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 y<thirdLength (horizonX k) /\ y=thirdDate (thirdLength y)+3 /\ trainPrice d (rowPrice d r y).
End lin3e774_thirdrow.

Module lin3e774_choice.
Import String lin3e38_lvl lin3e642_pay lin3e572_real lin3e565_seed lin3e565_tail lin3e641_early lin3e572_depth lin3e41_fin lin3e597_fund
 lin3e653_start lin3e768_choose lin3e768_test lin3e774_inside lin3e772_index lin3e769_test lin3e772_test lin3e774_paid lin3e774_thirdrow
 lin3e774_third lin3e774_residue.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e729_inner.beforeTwo horizonY horizonX lin3e570_row.rowPrice lin3e227_upper.tollL.
Definition thirdTrain k :=
 extra k=true -> (15*chargeAt (PL k 3) (excessPrice k)<=352*scale (PL k 3))%Z.
End lin3e774_choice.

Module lin3xu0_level.
(* The sizes of the rows of a level, computed from their list of states: a state changes the size of its row by a bounded amount (rowV_grow). *)
(* Sizes. oldV: the row before any law, paid and with its deadline not raised (the rows of lin3i48_shape.rowsOf). *)
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle
 lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter lin3xu0_state.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits lin3e653_start.horizonX
 lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt.
Definition oldV k j : rowD := (rD k j,rR k j,rU k j,rM k j,lin3e729_caller.returnFields (rD k j) (rR k j) (rU k j)).
Definition cost k j (b:bool) : nat := if b then dP (rD k j)+3+rM k j else 0.
Lemma saved_next d r u h t : savedCount d r u h (S t)=wideMarker d r (u+t). Proof. reflexivity. Qed.
Lemma raise_grow d r x m : x<=m -> rowGrow d r x (S m)<=rowGrow d r x m+(dP d+3+m).
Proof.
 intro L. unfold lin3f27_link.rowGrow. replace (S m-x) with (S (m-x)) by lia. rewrite saved_next,Nat.mul_succ_l. replace (x+(m-x)) with m by lia.
 pose proof (lin3w11_size.wide_half d r m). pose proof (Nat.Div0.div_le_upper_bound m 2 m ltac:(lia)). lia.
Qed.
Lemma step_grow d r x m : S x<m -> rowGrow d r (S x) m<=rowGrow d r x m.
Proof.
 intro L. unfold lin3f27_link.rowGrow. replace (m-S x) with (S (m-S (S x))) by lia. replace (m-x) with (S (S (m-S (S x)))) by lia. rewrite !saved_next.
 replace (S x+(m-S (S x))) with (x+S (m-S (S x))) by lia. rewrite (Nat.mul_succ_l (S (m-S (S x)))).
 pose proof (Nat.div_mod_eq x 2). pose proof (Nat.div_mod_eq (S x) 2). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia.
Qed.
Lemma grow_one d r u m (v:lin3e257_budget.fields) : rowsGrow (cons (d,r,u,m,v) nil)=rowGrow d r u m. Proof. cbn [lin3f27_fold.rowsGrow]. apply Nat.add_0_r. Qed.
Lemma unpaid_grow d r x m (b:bool) : S x<m -> rowGrow d r (S x) (if b then S m else m)<=rowGrow d r x m+(if b then dP d+3+m else 0).
Proof.
 intro J. destruct b.
 - exact (Nat.le_trans _ _ _ (step_grow d r x (S m) ltac:(lia)) (raise_grow d r x m ltac:(lia))).
 - rewrite Nat.add_0_r. exact (step_grow d r x m J).
Qed.
Lemma rowV_grow k j b st : 6<=k -> Fact k j st -> rowsGrow [rowV k j b st]<=rowsGrow [oldV k j]+cost k j b.
Proof.
 intros K F. unfold rowV,oldV,lin3xe2_row.lowOf,lim,cost. cbv zeta.
 destruct (lin3xu0_row.date_stop k j K) as (Le & _).
 destruct st;cbn [Fact] in F;cbv zeta in F;rewrite !grow_one.
 1,2,3:destruct b;[exact (raise_grow _ _ _ _ Le)|rewrite Nat.add_0_r;apply le_n].
 - exact (unpaid_grow _ _ _ _ b (proj1 (proj2 (proj2 F)))).
 - exact (unpaid_grow _ _ _ _ b (proj1 (proj2 (proj1 F)))).
 - exact (unpaid_grow _ _ _ _ b (proj1 (proj2 (proj1 F)))).
Qed.
Lemma old_0 k : oldV k 0=lin3i48_shape.secondRow k. Proof. reflexivity. Qed.
Lemma old_1 k : 6<=k -> oldV k 1=lin3i48_shape.thirdRow k. Proof. intro K. unfold lin3i48_shape.thirdRow. cbv zeta. rewrite (lin3i49_final.third_base k K). reflexivity. Qed.
Lemma old_2 k : oldV k 2=lin3i48_shape.fourthRow k. Proof. reflexivity. Qed.
Lemma old_3 k i : oldV k (3+i)=lin3i48_shape.aboveRow k i.
Proof. unfold oldV. change (3+i) with (S (S (S i))). rewrite (lin3xu0_row.up_date k (S i)),(lin3xu0_row.up_dead k (S i)). reflexivity. Qed.
Lemma old_above k z : lin3i48_shape.aboveRows k z=List.map (oldV k) (List.seq 3 z).
Proof.
 induction z as [|z IH];[reflexivity|]. change (lin3i48_shape.aboveRows k (S z)) with (lin3i48_shape.aboveRows k z++[lin3i48_shape.aboveRow k z]).
 rewrite List.seq_S,List.map_app,IH,<-old_3. reflexivity.
Qed.
Lemma old_rows k z : 6<=k -> lin3i48_shape.rowsOf k z=List.map (oldV k) (List.seq 0 (3+z)).
Proof.
 intro K. unfold lin3i48_shape.rowsOf. rewrite <-old_0,<-(old_1 k K),<-old_2,old_above. generalize (oldV k). intro g. reflexivity.
Qed.
Section Level.

End Level.
End lin3xu0_level.

Module lin3xu0_arr.
(* What the entry of a level leaves of row two, for each state of row two but Tie and Carry (head_law, and head_occ when the root gives it one more
   visit). *)
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle
 lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter lin3xu0_state.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation horizonX := lin3e653_start.horizonX.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Import lin3w48_fast.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rU := lin3xu0_row.rU.
Local Notation tollL := lin3e227_upper.tollL.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt.
Definition okPaid (st:rstate) : bool := match st with Paid | Tall => true | _ => false end.
Section Arr.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Lemma k7 : 6<=k. Proof. clear - Kz. lia. Qed.
(* Row two, not Carry. *)
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation x := (horizonX k).
Local Notation d2 := (lin3e437_six.secondD k).
Local Notation r2 := (lin3e554_source.initialUpper k).
Local Transparent lin3e786_switch.secondToll.
Lemma toll_cheap : (rowPrice d2 r2 x<tollL (dP d2))%Z -> lin3e786_switch.secondToll k=false.
Proof. intro H. unfold lin3e786_switch.secondToll. cbv zeta. apply Z.leb_gt. exact H. Qed.
Theorem head_paid : Fact k 0 Paid -> lin3e786_test.secondOK k=true /\ lin3e786_switch.secondToll k=true.
Proof.
 intros (_ & Pd). assert (Tl:lin3e786_switch.secondToll k=true) by (unfold lin3e786_switch.secondToll;cbv zeta;apply Z.leb_le;exact Pd).
 split;[|exact Tl]. unfold lin3e786_test.secondOK. cbv zeta. rewrite Tl. reflexivity.
Qed.
Local Opaque lin3e786_switch.secondToll Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat
 N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL
 lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Theorem head_law s2 : s2<>Tie -> s2<>Carry -> Fact k 0 s2 -> SecondLaw n0 C (rowV k 0 false s2).
Proof.
 intros N1 N2 F. pose proof k7 as K. destruct s2;try (exfalso;exact (N1 eq_refl));try (exfalso;exact (N2 eq_refl)).
 1,2:destruct (head_paid F) as (Ok & Tl);exact (lin3xs4_rows.second_law_tight n0 z Kz Ok Tl).
 - cbn [Fact] in F. cbv zeta in F. destruct F as (_ & O). change (lin3xe2_row.oddRow d2 r2 x (S (finalK k))) in O. destruct O as (Od & J & Cap & Tl & _ & W & _). split.
   + unfold lin3e786_test.secondOK. cbv zeta. rewrite Od. rewrite (toll_cheap Tl). reflexivity.
   + intro U. assert (Hf:S x/2=S (x/2)) by (pose proof (Nat.div_mod_eq x 2);pose proof (Nat.div_mod_eq (S x) 2);pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia));lia).
     pose proof (lin3v18_second.second_low_odd k C U (toll_cheap Tl) Od ltac:(lia) Cap (fun _=>or_introl (eq_ind _ (fun a=>_<=a) W _ Hf))) as E.
     rewrite E. reflexivity.
 - cbn [Fact] in F. cbv zeta in F. destruct F as (O & M4 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. change (15*lin3e772_index.chargeAt (dP d2) (rowPrice d2 r2 x)<=352*4^Z.of_nat (dP d2))%Z in Ch. destruct O as (Ev & _ & _ & _ & Tl & _). split.
   + unfold lin3e786_test.secondOK. cbv zeta. rewrite (toll_cheap Tl). change (rU k 0) with x in M4. rewrite M4. unfold lin3e774_residue.scale. rewrite (proj2 (Z.leb_le _ _) Ch). apply Bool.orb_true_r.
   + intro U. rewrite (lin3v18_second.second_low_even k C U (toll_cheap Tl) Ev). reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K
 lin3e83_law.pK lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL
 lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Theorem head_occ s2 : 12<=C -> C mod 4=3 -> okPaid s2=true -> Fact k 0 s2 -> SecondLaw n0 (S C) (rowV k 0 true s2).
Proof.
 intros L M O F. assert (F':Fact k 0 Paid) by (destruct s2;try discriminate O;exact F). destruct (head_paid F') as (Ok & Tl).
 assert (E:rowV k 0 true s2=lin3x05_pass.secondOcc k) by (unfold lin3x05_pass.secondOcc;cbv zeta;rewrite (lin3xs4_rows.final_more n0 L M);destruct s2;try discriminate O;reflexivity).
 rewrite E. exact (lin3xs4_rows.second_law_three n0 z Kz Z1 Ok Tl).
Qed.

End Arr.
End lin3xu0_arr.

Module lin3xu8_visit.
(* A row met at an even unpaid date, for any row (d,r) and any visit state A. At u = 2 mod 4 the row is spent, at u = 0 mod 4 it carries one more visit
   into the row above it.
   spent_visit : u = 2 mod 4, price over the ceiling and under the toll, trainPrice, room for the merge -> the row is (S u, paidFields), the rows above
   are untouched
   carry_visit : u = 0 mod 4, the same and the slot ready, the row above walks one more visit -> the row is (S u, extraFields), the rows above are as
   that walk left them
   spent_room : the room for the merge, from the row's gap being rich *)
Import Individual62 lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_row lin3e647_price.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation tollL := lin3e227_upper.tollL.
Theorem spent_visit A d r i u m R z c :
 let P:=dP d in let x:=rowPrice d r u in let g:=lin3e767_fund.slotFee d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> u=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) -> readyRow d r i u m -> (dM d<x<tollL P)%Z ->
 lin3e774_inside.trainPrice d x -> (lin3e34_tr.MRof P x<=Z.of_N g-4)%Z ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (rowRuns d r (S u) m (lin3f34_rows.paidFields P x g) R) m [] dst.
Proof.
 intros P x g Flex Walk Lt Ph Ready Price Band Room Start (Pres & View & Tail).
 rewrite (lin3e767_fund.phase_one d r u Ph) in View.
 destruct (lin3e774_single.train_single A d r i u m z R c _ g Flex Walk Lt Ready Price Band Room Start Pres View) as (dst & Run & Out).
 rewrite Tail in Out. cbn [runsZ] in Out.
 assert (E:u mod 2=0) by (rewrite Ph;unfold lin3e565_seed.thirdDate;set (q:=lin3e565_tail.thirdLength u);replace (S (9+4*q)) with ((2*q+5)*2) by lia;apply Nat.Div0.mod_mul).
 rewrite (lin3f34_rows.paid_row d r u m g R E) in Out. exists dst. exact (conj Run Out).
Qed.
Theorem carry_visit A d r i u m R z c U :
 let P:=dP d in let x:=rowPrice d r u in let h:=lin3e565_tail.thirdLength u in let t:=lin3e565_seed.thirdDate h in
 let g:=lin3e570_slots.feeAt d r t in let gf:=lin3e570_slots.savedAt d r t (lin3e566_stream.rowGap d r h) in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> u=t+3 -> readyRow d r i u m -> (dM d<x<tollL P)%Z ->
 lin3e774_inside.trainPrice d x -> lin3e769_ready.slotReady P x g -> (0<=lin3e230_cost.thirdGap P gf)%Z ->
 lin3e672_lean.walks (Pnx P) (lin3e525_tick.further P x g gf) [] R [] U ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (rowRuns d r (S u) m (lin3f34_rows.extraFields P x g) U) m [] dst.
Proof.
 intros P x h t g gf Flex Walk Lt Ph Ready Price Band Slot Room Child Start (Pres & View & Tail).
 rewrite (lin3e768_prior.phase_three d r u Ph) in View.
 destruct (lin3e774_resume.train_pair A d r i u m z R c _ g gf U Flex Walk Lt Ready Price Band Slot Room Tail Child Start Pres View) as (dst & Run & Out).
 assert (E:u mod 2=0) by (rewrite Ph;unfold t,lin3e565_seed.thirdDate;replace (9+4*h+3) with ((2*h+6)*2) by lia;apply Nat.Div0.mod_mul).
 rewrite (lin3f34_rows.extra_row d r u m g U E) in Out. exists dst. exact (conj Run Out).
Qed.
Theorem spent_room d r u :
 let h:=lin3e565_tail.thirdLength u in let P:=dP d in
 lin3e42_fast.RegA P -> lin3e583_block.routePaid d r h -> (0<=rowPrice d r (lin3e565_seed.thirdDate h))%Z ->
 (lin3e772_index.chargeAt P (rowPrice d r u)<=24*4^Z.of_nat P)%Z ->
 (lin3e34_tr.MRof P (rowPrice d r u)<=Z.of_N (lin3e767_fund.slotFee d r u)-4)%Z.
Proof.
 intros h P R A V C. unfold lin3e767_fund.slotFee. cbv zeta. fold h.
 exact (lin3e772_rich.full_paid P _ _ _ R (lin3e583_block.route_rich d r h R A) V C).
Qed.
End lin3xu8_visit.

Module lin3xu8_three.
(* Row three passes with any runs X above it, for every level.
   train_direct : the price conditions of the train without a band test: only the cap 352/15 tops and the row's own digits.
   third_any : row three in any state but Carry, the entry at thirdStart with any runs X -> before row two with rowsRuns [rowV k 1 false s3] X. *)
Import String lin3e38_lvl lin3e642_pay lin3e572_real lin3e565_seed lin3e565_tail lin3e641_early lin3e572_depth lin3e41_fin lin3e597_fund
 lin3e653_start lin3e768_choose lin3e768_test lin3e774_inside lin3e772_index lin3e769_test lin3e772_test lin3e774_paid lin3e774_thirdrow
 lin3e774_third lin3e774_residue.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e729_inner.beforeTwo horizonY horizonX lin3e570_row.rowPrice lin3e227_upper.tollL.
Lemma train_direct k :
 6<=k -> extra k=true -> lin3e774_choice.thirdTrain k ->
 if needsCarry k then lin3e774_thirdrow.trainPair k else lin3e774_paid.trainSingle k.
Proof.
 intro K. set (x:=horizonX k). set (y:=horizonY k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 intros E Test.
 destruct (lin3e772_test.excess_mark k K E) as [Pos Mod].
 assert (Price:lin3e774_inside.trainPrice (d4K k 0 0 0) (lin3e772_test.excessPrice k)) by
    exact (conj Pos (conj (Test E) (lin3e774_third.third_good k _ ltac:(lia) Mod))).
 unfold extra,missing in E. cbv zeta in E. fold x y in E.
 rewrite !Bool.andb_true_iff,Nat.ltb_lt,Nat.eqb_eq in E. destruct E as [[J Even] _].
 pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as W.
 change (visits_left (k-6)<=thirdLength y) in W. pose proof (left_enough (k-6)) as L.
 assert (H:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (k-6)<=(y-9)/4) in W;lia).
 pose proof (phase_cases y H Even) as C.
 change (if needsCarry k then y=thirdDate (thirdLength y)+3 else y=S (thirdDate (thirdLength y))) in C.
 unfold lin3e774_thirdrow.trainPair,lin3e774_paid.trainSingle. cbv zeta. fold x y.
 cbv beta iota zeta delta [thirdData desc base].
 rewrite (start_regular k x ltac:(lia) X).
 destruct (needsCarry k);exact (conj J (conj C Price)).
Qed.
Import lin3e221_loop lin3r_rules.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowV := lin3xu0_state.rowV.
Theorem third_any n X c s3 :
 let k:=level n in 6<=k -> s3<>lin3xu0_state.Carry -> lin3xu0_state.Fact k 1 s3 -> lin3e767_four.thirdStart n X c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (rowsRuns [rowV k 1 false s3] X) dst.
Proof.
 intros k K N F Start. destruct (lin3xu0_arrive.three_same k s3 K N F) as (E & O). rewrite E. unfold lin3e767_four.thirdStart in Start. fold k in Start.
 destruct O as [S3|(Ex & Ok)].
 - assert (Tt:lin3e774_choice.thirdTrain k) by (intros _;unfold lin3e772_test.excessPrice;exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 S3))))))).
   pose proof (train_direct k K (lin3w54_third.extra_even k S3) Tt) as Tr. rewrite (lin3w54_third.carry_even k S3) in Tr.
   destruct (lin3e774_paid.one_train n X c K Tr Start) as (dst & Run & At).
   exists dst. split;[exact Run|]. unfold lin3xe2_rows.row3. rewrite (lin3w54_third.extra_even k S3).
   rewrite <-(lin3f34_rows.paid_third_rows k X (lin3w54_third.even_date k S3)). exact At.
 - destruct (lin3e766_base.third_retry n X c K (proj1 (lin3e768_choose.test_old k) Ex) Start) as (dst & Run & At).
   exists dst. split;[exact Run|]. unfold lin3xe2_rows.row3. rewrite Ex.
   assert (Eq:lin3e766_base.thirdRuns k X=rowsRuns [lin3xe2_rows.rowX (d4K k 0 0 0) (lin3e566_law.thirdValue k 0) (horizonY k) (thirdLength (horizonX k))] X).
   { rewrite <-(lin3xe2_rows.one_runs _ _ _ _ 2 X Ok). unfold lin3e766_base.thirdRuns. rewrite <-(lin3i49_final.third_base k K). reflexivity. }
   change (lin3e729_inner.beforeTwo n (lin3e766_base.thirdRuns k X) dst) in At. rewrite Eq in At. exact At.
Qed.
End lin3xu8_three.
