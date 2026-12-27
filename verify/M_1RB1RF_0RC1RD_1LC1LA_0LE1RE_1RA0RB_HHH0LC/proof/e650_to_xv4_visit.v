(* 32 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e103_to_xv8_ftr e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third
 e20_to_ex5_tie e221_to_e613_wide e224_to_e483_uniform e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e252_to_e391_range e259_to_i38_budget e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e313_to_e593_input e318_to_e675_turn
 e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e40_to_e108_tow e426_to_f44_endv e437_to_e566_core
 e445_to_i49_final e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e549_to_i12_two e554_to_e596_marker
 e558_to_h89_step e565_to_exv_law e569_to_e597_land e570_to_e617_path e577_block_to_depth e577_to_h36_gate e585_to_e684_depth e586_to_e762_edge
 e629_to_e636_short e630_to_e674_lift e644_to_e648_wide e645_to_e665_all e652_to_i37_row e674_to_i47_put e678_to_e716_rear e732_to_v12_mid
 e74_to_e196_spill e766_to_xt2_walk e83_to_e89_tokj m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e650_pair.
Import List lin3e221_loop lin3e617_path lin3e584_row lin3e584_plan lin3e570_row lin3e572_step lin3e642_pay lin3e642_call lin3e565_seed lin3e647_cut
 lin3e596_link lin3e566_law lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e550_first
 lin3e650_root lin3e650_third lin3e650_last lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize frameRows lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper lin3e554_guard.upperValue rowFund
 profile amount rowIn secondD.
Definition prefix1 k : chain := [(secondD k,initialUpper k)].
Definition prefix2 k : chain := prefix1 k++[(desc (thirdData k 0),base (thirdData k 0))].
Lemma third_limit n x y :
 let k:=level n in
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 hasLimit n (prefix1 k) (desc (thirdData k 0)) (base (thirdData k 0)) y.
Proof.
 intros k K X Y. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 change (hasLimit n (prefix1 k) (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) y).
 rewrite (start_regular k x ltac:(lia) X).
 assert (V:hasLimit n (prefix1 k) (d4K k 0 0 0) (thirdValue k 0) (thirdLength x)).
 { refine (caller_limit n [] (secondD k) (initialUpper k) x (d4K k 0 0 0) (thirdValue k 0) x K X ltac:(lia)
     (le_n x) _ (root_limit _ _ K X) _).
   - exact (conj (link_paid _ _ _ A) I).
   - intros i H. exact (regular_paid3 k x i ltac:(lia) X (proj2 H)). }
 destruct (Nat.eq_dec y (thirdLength x)) as [->|N];[exact V|].
 assert (H:y<thirdLength x) by (pose proof (proj1 (proj2 Y));lia).
 destruct (third_loss k x y K X Y H) as [F G].
 exact (first_cut _ _ _ _ _ _ _ y (proj1 V) H F G).
Qed.
Theorem fourth_limit n a x y :
 let k:=level n in
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 hasLimit n (prefix2 k) (profile k 0) (amount k 0) (thirdLength y).
Proof.
 intros k E X Y. assert (K:6<=k) by lia.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _)) as A.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (third_tail x ltac:(lia)) as R.
 pose proof (proj1 (proj2 Y)) as U.
 pose proof (proj2 (third_room k a x y E X Y)) as W.
 change (visits_left (S a)<=thirdLength y) in W. pose proof (left_enough (S a)) as Min.
 assert (Z0:9<=y) by (unfold thirdLength in W;pose proof (Nat.Div0.mul_div_le (y-9) 4);lia).
 pose proof (third_tail y Z0) as T.
 refine (caller_limit n (prefix1 k) (desc (thirdData k 0)) (base (thirdData k 0)) y (profile k 0) (amount k 0) x
    K X Z0 _ _ (third_limit n x y K X Y) _).
 - change (thirdDate y<=x). unfold thirdDate in *. lia.
 - split.
   + intros i H. change (i<=thirdDate (thirdLength y)) in H.
     exact (link_paid _ _ _ (A 0 ltac:(lia)) i (Nat.le_trans _ _ _ H (Nat.le_trans _ _ _ (proj1 T) U))).
   + exact (conj (link_paid _ _ _ (A 1 ltac:(lia))) I).
 - intros i L.
   change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)).
Qed.
End lin3e650_pair.

Module lin3e654_pair.
Import List lin3e221_loop lin3e617_path lin3e584_row lin3e584_plan lin3e570_row lin3e572_step lin3e642_pay lin3e642_call lin3e565_seed lin3e596_link
 lin3e566_law lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e550_first lin3e636_base lin3e650_root
 lin3e650_third lin3e650_last lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_start lin3e653_site lin3e654_focus
 lin3e654_root lin3e654_keep.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper lin3e554_guard.upperValue profile amount rowIn
 rowPrice firstPrice visits_left thirdLength rowFund clockState stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow horizonX horizonY fourthAge present pinned secondD.
Lemma pin_third n :
 let k:=level n in let y:=horizonY k in let f:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 6<=k -> returns n (lowerSite k) f r y (callerState n (prefix1 k) f r).
Proof.
 intros k y f r K.
 set (x:=horizonX k). pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 fold x y in X,Y.
 set (s:=Site 1 (secondD k) (initialUpper k) x).
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 pose proof (root_limit n x K X) as V.
 assert (F:forall i,thirdDate (thirdLength x)<=i<x -> rowFund (secondD k) (initialUpper k) i)
    by (intros i I;exact (regular_paid3 k x i ltac:(lia) X (proj2 I))).
 assert (D:due ([]++[(secondD k,initialUpper k)]) (thirdLength x)) by exact (conj (link_paid _ _ _ A) I).
 unfold r,f. change (returns n (lowerSite k) (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) y
    (callerState n (prefix1 k) (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)))).
 rewrite (start_regular k x ltac:(lia) X).
 pose proof (caller_limit n [] _ _ x (d4K k 0 0 0) (thirdValue k 0) x K X ltac:(lia)
    (le_n _) D V F) as T.
 pose proof (pin_caller n s [] _ _ x (d4K k 0 0 0) (thirdValue k 0) ltac:(lia) V (pin_root n x K X) F) as U.
 exact (pin_change n (d4K k 0 0 0) (thirdValue k 0) 1 (visitDate (prefix1 k)) _ y s _ K eq_refl eq_refl
   (before_shift (prefix1 k) ltac:(change (1<=3);lia)) T U (proj1 (proj2 Y)) (third_loss k x y K X Y)).
Qed.
Theorem pin_fourth n a :
 let k:=level n in let d:=profile k 0 in let r:=amount k 0 in
 k=a+7 -> tracked n (lowerSite k) 2 (visitDate (prefix2 k)) d r
    (thirdLength (horizonY k)) (callerState n (prefix2 k) d r).
Proof.
 intros k d r E. assert (K:6<=k) by lia.
 set (x:=horizonX k). set (y:=horizonY k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 split;[exact (fourth_limit n a x y E X Y)|].
 pose proof (proj2 (third_room k a x y E X Y)) as W.
 change (visits_left (S a)<=thirdLength y) in W. pose proof (left_enough (S a)).
 assert (Z0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);change (visits_left (S a)<=(y-9)/4) in W;lia).
 refine (pin_caller n _ (prefix1 k) _ _ y d r Z0 (third_limit n x y K X Y) (pin_third n K) _).
 intros i L. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
 rewrite (start_regular k x ltac:(lia) X).
 pose proof (proj1 (proj2 Y)).
 exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)).
Qed.
End lin3e654_pair.

Module lin3e665_early.
Import lin3e530_ledger lin3e38_lvl lin3e39_inst lin3e573_order lin3e9_inv lin3e40_x lin3e39_ncfz lin3e40_w4 lin3e316_wide lin3e641_early lin3e641_seed
 lin3e650_second lin3e650_third lin3e566_law lin3e596_marker lin3e597_fund lin3e597_permit lin3e597_order lin3e597_cut lin3e550_first lin3e554_source
 lin3e565_tail lin3e437_six lin3e658_lower lin3e665_align lin3e41_fin.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital lamT kapT PL lin3e9_unit.AP lin3e15_cross.WokG mZ firstPrice thirdValue initialUpper
 thirdLength.
Theorem later_second k x :
 6<=k -> firstPrice k x -> durable (secondD k) (initialUpper k) x.
Proof.
 intros K X.
 pose proof (proj1 (proj1 (second_loss k x K X))) as D.
 pose proof (early_limit6 k (k-6) x ltac:(lia) X) as A.
 pose proof (age_floor (S (S (k-6)))).
 apply (later_aligned _ _ _ D (wide_middle k _ _ _ ltac:(lia)) (hres3_T k ltac:(lia))). intros j J.
 unfold valueAt. rewrite scale3_here,offset3_here.
 exact (proj2 (marker_class k x j ltac:(lia) ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))
   ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
Qed.
Theorem later_third k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x ->
 durable (d4K k 0 0 0) (thirdValue k 0) y.
Proof.
 intros K X Y L.
   pose proof (proj1 (proj1 (third_loss k x y K X Y L))) as D.
   assert (W:wide (d4K k 0 0 0)).
   { split;[exact (regPL k 3 ltac:(lia))|]. split;[reflexivity|].
     exact (conj (proj2 (clsX_D ucb3 (or_introl eq_refl))) (wokG4_K k ltac:(lia))). }
   pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as A.
   pose proof (age_floor (k-6)).
   pose proof (Nat.Div0.mul_div_le (y-9) 4). change (S (bound_age (k-6))<=(y-9)/4) in A.
   apply (later_aligned _ _ _ D W (hres4_T k ltac:(lia))). intros j J.
   change ((passAt (lamT 2) (kapT k 2) (thirdValue k 0) y j mod mZ (k+9)=c4h k)%Z).
   pose proof (Nat.Div0.mul_div_le y 2).
   rewrite (at_regular k x y j ltac:(lia) X L),(age_regular k x y j ltac:(lia) X L ltac:(lia)).
   apply fourth_regular;lia.
Qed.
End lin3e665_early.

Module lin3e668_wrap.
Import List lin3e221_loop lin3e514_deficit lin3e525_bridge lin3e20_zone lin3e91_chain lin3e544_head lin3e636_ports lin3e437_six lin3e554_source
 lin3e650_root lin3e666_tail lin3e558_idle.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e634_pass.marked
 lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill
 lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT
 lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue lin3e584_plan.amount secondD lin3e565_tail.thirdLength lin3e636_base.clockState
 lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present flexible
 lin3e584_row.profile lin3e570_row.rowFund lin3e578_head.rootCall rootShape rootStock freeAt lin3h17_e546_gate.rootLimit.
Definition rootEnd n C R t c :=
 let k:=level n in
 exists z T, rootShape k C z /\ rootStock k z /\ freeAt n (Fb1R (S n)) T C z c /\
   runsZ (upstairs k) (List.tl z) T=runsZ (upstairs k) t R.
Definition extended n m C : visitState :=
 let k:=level n in
 fun R j t c => if j<=?m then callerState n [] (secondD k) (initialUpper k) R j t c
                else rootEnd n C R t c.
Local Transparent flexible secondD lin3e636_base.clockState.
Lemma extended_split n m C : flexible (upstairs (level n)) (extended n m C).
Proof.
 intros R j z c T w H E. unfold extended in H |- *. destruct (j<=?m).
 - exact (clock_flexible _ _ _ _ _ _ _ _ _ _ H E).
 - destruct H as (x & y & A & B & F & Y). exists x,y. exact (conj A (conj B (conj F (eq_trans Y E)))).
Qed.
End lin3e668_wrap.

Module lin3e669_place.
Import lin3e227_upper lin3e40_cross lin3e41_tow lin3e570_row lin3e573_order lin3e577_tick lin3e594_pass lin3e594_prefix lin3e661_place lin3e664_solid
 lin3e9_inv.
Lemma install_any d r u h :
 let P:=dP d in
 LvD d -> intact d r u h -> h<=u -> paidSteps d r u h ->
 (tollL P<=valueAt d r u h)%Z ->
 goesUp P (rowIn d r u) [(passGaps d r u h,None,None)] [installed d r u h].
Proof.
 intros P D R H Steps Pay X.
 pose proof (solid_pass d r u h D R H Steps) as Cross.
 destruct (solid_record d r u h D R H) as [V W].
 destruct D as (Bound & _ & (Ok & Run & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) H0 Cross) as Act.
 cbv zeta in Act. fold P in V,W,Pos. rewrite V,W,<- (KR_KU _ H0) in Act.
 unfold tollL in Pay. exact (Act ltac:(lia) ltac:(lia)).
Qed.
End lin3e669_place.

Module lin3e670_full.
Import List lin3e41_tow lin3e664_prefix lin3e530_ledger lin3e594_prefix lin3e544_head lin3e664_solid lin3e9_unit lin3e15_ucls lin3e573_order
 lin3e594_pass lin3e669_align lin3e316_wide.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow
 lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e584_row.profile lin3e570_row.rowFund
 lin3e578_head.rootCall lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due rootLen passGaps lin3e661_place.installed lin3e659_bound.wideMarker.
Lemma full_price d r u m :
 viable d r -> m<=u ->
 (valueAt d r u m<=AP (dP d))%Z ->
 (forall i,i<=m -> (dlo d<=valueAt d r u i<=AP (dP d))%Z ->
    LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i))) ->
 paidSteps d r u (S m) /\ intact d r (S u) (S m).
Proof.
 intros V H X Land. pose proof V as (D & A & B & R).
 assert (L:forall i,i<=m -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
 { intros i I. split;[exact (floor_value d r u i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r u i u m D B ltac:(lia) H (le_n _) I) X). }
 split.
 - intros i I. split;[|exact (Land i ltac:(lia) (L i ltac:(lia)))].
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (L i ltac:(lia)))).
 - unfold intact,solid,saved,ledger,tagged. replace (S u-1) with u by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   pose proof (proj2 (proj2 (wide_bounds _ A))).
   pose proof (L i ltac:(lia)). unfold valueAt in *. lia.
Qed.
End lin3e670_full.

Module lin3e676_late.
Import List lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e41_tow lin3e617_lift lin3e570_row lin3e91_chain lin3e437_six
 lin3e554_source lin3e636_base lin3e650_root lin3e650_second lin3e668_last lin3e548_cut lin3e583_call lin3e668_wrap lin3e673_free lin3e674_clock
 lin3e674_root lin3e551_gap lin3e634_expose.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT
 lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength lin3e627_cost.firstLoss
 lin3e632_row.exactRow rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e672_lean.walks
 lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Local Transparent extended.
Theorem extended_walk n m C :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 6<=k -> lin3e548_cut.firstOver k C -> callDate m<C<=callDate (S m) ->
 walkingVisits (dP d) (rowIn d r) (S m) (extended n m C).
Proof.
 intros k d r K F L R j t c w Tail M H Path.
 unfold extended in H |- *. destruct (Nat.leb_spec0 j m);[|lia].
 destruct H as (z & T & B & Free). pose proof (no_caller _ _ _ _ _ _ _ B) as Eq.
 unfold d,r in Path. rewrite second_input,<-Eq in Path.
 assert (U:callDate j<C) by (unfold callDate in *;lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 destruct (walk_root k j z R Tail w K T (proj1 F _ U) Path) as (v & A & E & Sh & Stock & Rest).
 destruct (free_walk n _ R (callDate j) z c Tail v (earlier_room n (callDate j) (S (C-1)) ltac:(lia) Room) Free A)
   as (mid & Move & Next).
 set (b:=if S j<=?m then callDate (S j) else C).
 assert (W:callDate j<b<=C /\ b<=callDate (S j)).
 { unfold b. destruct (Nat.leb_spec0 (S j) m);unfold callDate in *;lia. }
 set (q:=b-S (callDate j)).
 assert (D:S (callDate j)+q=b) by (unfold q;lia).
 assert (J:S (callDate j) mod 4=0).
 { symmetry. apply (Nat.mod_unique _ _ (3+j));unfold callDate;lia. }
 replace (launch (S j)) with (S (callDate j)) in Sh by (unfold callDate,launch;lia).
 destruct (idle_end k (S (callDate j)) q v ltac:(clear - K k;lia) Sh
    (fun i I=>proj1 F i ltac:(clear - I W b q;lia)) ltac:(unfold callDate in *;(clear - J W b q;lia)) Stock) as (y & Y & P & G & V & Left).
 destruct (flat_prefix n (Fb1R (S n)) Tail _ q 0 v y mid
   (earlier_room n (S (callDate j)+q) (S (C-1)) ltac:(lia) Room)
   (route_prior _ _ _ _ _ _ _ _ _ _ (V false 0)) Next) as (dst & Run & Out).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Move Run)|].
 rewrite D in P,G,Out. rewrite E in Y. unfold b in P,G,Out,D.
 destruct (Nat.leb_spec0 (S j) m).
 - unfold callerState,clockState,lin3e617_lift.pending. fold k. rewrite second_input.
   exists y. split.
   + split;[exact P|]. exists v. split;[exact Rest|].
     replace q with 3 in G by (unfold callDate in D;lia).
     replace (S (callDate j)) with (launch (S j)) in G by (unfold launch,callDate;lia). exact G.
   + split;[rewrite Y;constructor|exact Out].
 - exists y,Tail. rewrite Y. exact (conj P (conj Left (conj Out eq_refl))).
Qed.
End lin3e676_late.

Module lin3e695_high.
Import lin3e573_order lin3e579_speed lin3e584_row lin3e591_orbit lin3e644_row lin3e644_transfer lin3e592_limit lin3e592_base lin3e648_wide
 lin3e641_seed lin3e658_lower lin3e579_age lin3e648_rules lin3e653_find.
Local Opaque lin3e570_row.rowFund lin3e39_inst.lamT lin3e39_inst.kapT lin3e9_unit.AP lin3e15_cross.WokG lin3e9_inv.mZ lin3e550_first.firstPrice
 lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e565_tail.thirdLength valueAt capital lin3e570_row.rowPrice.
Lemma clock_aligned k z a u :
 k=z+a+6 -> bound_age a<u -> k<lock z u.
Proof.
 intros E A. pose proof (speed_room z). pose proof (age_floor a).
 pose proof (Nat.div_mod u 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 unfold lock. rewrite Nat.mul_add_distr_l,Nat.mul_1_r.
 pose proof (Nat.mul_le_mono_r 2 (speed (S (rowIndex z))) (u/2) ltac:(lia)). lia.
Qed.
Lemma price_aligned k z a r A m :
 let d:=profile k z in let u:=limitAt d r m in
 6<=k -> k=z+a+6 -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 u<m -> alignedScan d r u.
Proof.
 intros d u K E H B L.
 pose proof (proj1 (proj2 (profile_rules k z a r A 5 K ltac:(lia) H B))) as Pos.
 pose proof (proj1 (profiles k z K ltac:(lia))) as D.
 pose proof (proj2 (provision_bounds k z _ _ K (proj1 H) D)) as High.
 destruct (proj1 (proj2 (limit_spec d r m))) as [R|R];fold u in R;[lia|].
 apply (late_scan k z r a u K ltac:(lia) (proj1 H)).
 apply (clock_aligned _ _ _ _ E).
 destruct (lt_dec (bound_age a) u);[assumption|].
 exfalso. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ R (Z.le_trans _ _ _ (row_order d r u (bound_age a) D Pos ltac:(lia)) High))).
Qed.
End lin3e695_high.

Module lin3e695_low.
Import lin3e530_ledger lin3e39_inst lin3e573_order lin3e9_inv lin3e40_w4 lin3e641_early lin3e641_seed lin3e650_second lin3e650_third lin3e566_law
 lin3e596_marker lin3e597_fund lin3e597_permit lin3e597_order lin3e597_cut lin3e550_first lin3e554_source lin3e565_tail lin3e437_six lin3e658_lower
 lin3e41_fin lin3e257_measured lin3e669_origin lin3e504_hist lin3e504_class lin3e548_cut lin3e695_turn.
Local Opaque lin3e570_row.rowFund lamT kapT lin3e9_unit.AP lin3e15_cross.WokG mZ firstPrice thirdValue initialUpper thirdLength capital
 lin3e570_row.rowPrice lin3e695_drop.linedUp.
Lemma root_marks k C :
 6<=k -> lin3e548_cut.firstOver k C ->
 markedFrom (lowD k 3) (lin3e504_hist.due k 0) C.
Proof.
 intros K F Q j L J.  pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le C 2).
   rewrite bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Lemma second_marks k x :
 6<=k -> firstPrice k x -> markedFrom (secondD k) (initialUpper k) x.
Proof.
 intros K X.
 pose proof (proj1 (proj1 (second_loss k x K X))) as D.
 pose proof (early_limit6 k (k-6) x ltac:(lia) X) as A.
 pose proof (age_floor (S (S (k-6)))).
 apply (marked_later (secondD k) (initialUpper k) x D (hres3_T k ltac:(lia))). intros j J.
 unfold valueAt. rewrite scale3_here,offset3_here.
 exact (proj2 (lin3e596_marker.marker_class k x j ltac:(lia) ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))
   ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
Qed.
Lemma third_marks k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x ->
 markedFrom (d4K k 0 0 0) (thirdValue k 0) y.
Proof.
 intros K X Y L.
   pose proof (proj1 (proj1 (third_loss k x y K X Y L))) as D.
   pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as A.
   pose proof (age_floor (k-6)).
   pose proof (Nat.Div0.mul_div_le (y-9) 4). change (S (bound_age (k-6))<=(y-9)/4) in A.
   apply (marked_later (d4K k 0 0 0) (thirdValue k 0) y D (hres4_T k ltac:(lia))). intros j J.
   change ((passAt (lamT 2) (kapT k 2) (thirdValue k 0) y j mod mZ (k+9)=c4h k)%Z).
   pose proof (Nat.Div0.mul_div_le y 2).
   rewrite (at_regular k x y j ltac:(lia) X L),(age_regular k x y j ltac:(lia) X L ltac:(lia)).
   apply fourth_regular;lia.
Qed.
End lin3e695_low.

Module lin3e696_return.
Import lin3e548_cut lin3e257_measured lin3e504_hist lin3e669_origin lin3e695_turn lin3e504_class.
Local Opaque firstTest lin3e606_gate.LevelInv lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
Lemma root_later k C :
 6<=k -> lin3e548_cut.firstOver k C ->
 markedFrom (lowD k 3) (lin3e504_hist.due k 0) (S C).
Proof.
 intros K F Q j L J.
 pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le (S C) 2).
 rewrite bottom_price by lia.
 exact (proj2 (lin3e504_class.marker_class k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
End lin3e696_return.

Module lin3e696_rise.
Import lin3e41_tow lin3e548_cut lin3e573_order lin3e664_prefix lin3e663_drift lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin
 lin3e675_zero lin3e695_edge lin3e570_row lin3e227_upper lin3e318_three lin3e665_align lin3e669_align lin3e546_gate lin3e504_update lin3e38_fin.
Local Opaque lin3e606_gate.LevelInv lin3e659_bound.wideMarker capital rowPrice valueAt.
Lemma large_next d r u j :
 viable d r -> rapid d -> (50<=dlam d)%Z -> j<=u ->
 (dM d<valueAt d r u j)%Z ->
 (tollL (dP d)<=valueAt d r (S u) j)%Z.
Proof.
 intros [D _] (_ & G & B & _ & _ & T) L J U.
 rewrite aged_mark by assumption. nia.
Qed.
Local Transparent capital.
Lemma root_spent k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> lin3e548_cut.firstOver k C ->
 (dM d<valueAt d r C (markerAt 2 C))%Z.
Proof.
 intros d r K H.
 pose proof (proj1 (proj2 (first_prefix k C K H))) as M.
 unfold d,r. rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
 change (lin3e38_fin.M2K k<old k (S C) (markerAt 2 C))%Z.
 apply Z.nle_gt. intro N. apply (proj2 H).
 exact (proj2 (limit_iff k C ltac:(lia)) N).
Qed.
Lemma root_next k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> lin3e548_cut.firstOver k C ->
 fitsRow d r (S C) (markerAt 2 C) /\ forced d r (S C).
Proof.
 intros d r K F. destruct (bottom_ready k K) as [V A].
 assert (H:(tollL (dP d)<=rowPrice d r (S C))%Z).
 { change (tollL (dP d)<=valueAt d r (S C) (S C/2))%Z.
   replace (S C/2) with (markerAt 2 C) by (unfold markerAt;rewrite Nat.add_1_r;reflexivity).
   exact (large_next d r C _ V A ltac:(change (50<=68317413376)%Z;lia)
      (proj1 (proj2 (first_prefix k C K F))) (root_spent _ _ K F)). }
 pose proof (proj2 (first_iff d r (S C) V A) H) as T.
 split;[unfold markerAt;rewrite Nat.add_1_r;exact T|exact (forced_fit d r _ A T)].
Qed.
End lin3e696_rise.

Module lin3e716_seed.
Import lin3e663_drift lin3e675_zero lin3e716_rear lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e548_cut lin3e669_origin
 lin3e669_first lin3e669_align lin3e716_fields lin3e716_empty lin3e670_initial lin3e695_edge lin3e695_law lin3e695_low lin3e696_rise lin3e696_return.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootLen lin3e594_prefix.passGaps.
Definition rootSeed k C u m B :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=markerAt 2 C in
 exists G a b T,rootFields k C G a b T /\
 let orig:=originalRear k G a b T in
 ((rootFirst k C /\ u=C /\ m=j /\ B=orig) \/
 (rootPays k C /\ rootLen k C=j /\ u=S C /\ m=j /\ B=paidRear d r C j orig) \/
 (rootEmpty k C /\ a=None /\ u=S C /\ m=S j /\ B=extraRear d r C j G b T)).
Lemma first_initial k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> rootFirst k C -> fitsRow d r C (markerAt 2 C) /\ forced d r C.
Proof.
 intros d r K T. destruct (bottom_ready k K) as [V A].
 assert (B:fitsRow d r C (markerAt 2 C) /\ forced d r C).
 { pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
   destruct T as [T|[E T]].
   - pose proof (proj2 (first_iff d r C V A) T) as X. split;[|exact (forced_fit d r C A X)].
     unfold markerAt,fitsRow in *. destruct X as [X|[X P]];[left;lia|right;split;[lia|exact P]].
   - destruct (reached_bar d r C (C/2) (le_n _) T) as [P U].
     split;[left;unfold markerAt;lia|exact P]. }
 exact B.
Qed.
Lemma seed_ready k C u m B :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> lin3e548_cut.firstOver k C -> rootSeed k C u m B ->
 C<=u<=S C /\ forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros d r K F (G & a & b & T & Fields & Case).
 destruct (bottom_ready k K) as [V A].
 pose proof (proj1 (proj2 (first_prefix k C K F))) as M.
 assert (Next:forall j,markerAt 2 C<=j<=S C ->
  forall t,canKeep d r (S C+t) (savedCount d r (S C) j t)).
 { intros j [P U]. destruct (root_next k C K F) as [W H].
   refine (keep_later d r (S C) j 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia))
    U _ H (root_later k C K F)).
   unfold fitsRow in *. fold d r in W. destruct W as [X|[X Y]];[left;lia|right;split;[lia|exact Y]]. }
 destruct Case as [(X & -> & -> & _)|[(_ & _ & -> & -> & _)|(_ & _ & -> & -> & _)]].
 - destruct (first_initial k C K X) as [J H]. split;[lia|].
   exact (keep_later d r C _ 0 V eq_refl A (bottom_long k C C K F (le_n _))
     M J H (root_marks k C K F)).
 - split;[lia|apply Next;lia].
 - split;[lia|apply Next;lia].
Qed.
End lin3e716_seed.

Module lin3e729_ready.
Import List lin3e584_row lin3e38_lvl lin3e644_row lin3e648_rules lin3e566_law lin3e597_cut lin3e565_tail lin3e41_fin lin3e550_first lin3e650_third
 lin3e648_wide lin3e653_find lin3e658_profile lin3e658_lower lin3e665_all lin3e665_early lin3e591_orbit lin3e695_turn lin3e695_line lin3e695_low
 lin3e695_high lin3e729_row.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude
 lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests lin3e39_inst.lamT lin3e39_inst.kapT thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e437_six.secondD lin3e642_pay.visits_left thirdLength
 lin3e636_base.clockState limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY
 lin3e570_row.rowPrice firstPrice lin3e570_row.rowIn lin3e664_head.pays lin3e570_row.present lin3e666_tail.flexible profile lin3e570_row.rowFund
 lin3e674_clock.walkingVisits lin3e729_caller.returnFields lin3e20_zone.runsZ.
Lemma ready_third k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 readyRow (d4K k 0 0 0) (thirdValue k 0) 2 y (thirdLength x).
Proof.
 intros K X Y J.
 destruct (proj1 (third_loss k x y K X Y J)) as (Lv & Pos & _ & (Lo & _) & _).
 split;[exact (conj Lv (conj (regPL k 3 ltac:(lia)) (conj Pos Lo)))|].
 exact (conj eq_refl (conj (proj1 (proj2 (extend_third k x y K X Y J)))
   (conj (later_third k x y K X Y J) (conj (third_lined k K) (third_marks k x y K X Y J))))).
Qed.
Lemma ready_higher k z r a B m :
 let d:=profile k z in let u:=limitAt d r m in
 6<=k -> k=z+a+6 -> rowFacts k z r a B -> (z=0 -> B=adjustment z) ->
 readyRow d r (3+z) u m.
Proof.
 intros d u K E H A J.
 destruct (profiles k z K ltac:(lia)) as (D & R & _ & _ & Digit).
 pose proof (proj1 (proj2 (profile_rules k z a r B 5 K ltac:(lia) H A))) as Pos.
 pose proof (proj2 (proj2 (proj1 H))) as Low.
 split;[exact (conj D (conj (proj1 R) (conj Pos Low)))|].
 split;[replace (3+z) with (S (S (S z))) by lia;reflexivity|].
 split;[exact (proj1 (proj2 (extend_profile k z _ _ _ u K ltac:(lia) H A)))|].
 split;[exact (later_profile k z _ _ _ u K ltac:(lia) H A)|].
 split;[exact (profiles_lined k z K ltac:(lia))|].
 apply (marked_later d r u D);[rewrite Z.add_comm;exact Digit|].
 exact (price_aligned k z a r B m K E H A J).
Qed.
End lin3e729_ready.

Module lin3e729_inner.
Import List lin3e221_loop lin3e617_path lin3r_rules lin3e41_tow lin3e584_row lin3e584_plan lin3e570_row lin3e572_step lin3e642_pay lin3e642_call
 lin3e565_seed lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e550_first lin3e650_root
 lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock lin3e695_turn
 lin3e729_caller lin3e729_row lin3e729_ready.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper
 lin3e554_guard.upperValue amount secondD visits_left thirdLength lin3e636_base.clockState lin3e653_site.stamp lin3e653_find.limitAt
 lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY lin3e653_site.fourthAge rowPrice firstPrice rowIn
 lin3e664_head.pays present flexible profile rowFund walkingVisits returnFields lin3e20_zone.runsZ.
Definition beforeTwo n T c :=
 let k:=level n in let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 exists z,callerState n [] d r T x z c /\ returnedRow d r x z [].
End lin3e729_inner.

Module lin3e730_pass.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound lin3e664_solid lin3e664_prefix lin3e695_turn lin3e716_rear lin3e716_turn lin3e716_iter
 lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e668_wrap lin3e650_second lin3e653_start lin3e658_lower lin3e665_early
 lin3e676_late lin3e695_edge lin3e695_line lin3e695_low lin3e38_lvl lin3e720_land lin3e720_second lin3e729_slots lin3e729_inner.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e544_head.rootShape lin3e558_idle.rootStock
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit horizonX finalCall rearAfter.
Definition rowBase k R := oldSlots (secondD k) (initialUpper k) (horizonX k) R.
Definition withBase n C B c :=
 let k:=level n in let m:=finalCall C in let d:=secondD k in let r:=initialUpper k in
 exists R w,landed n C R w c /\ startTwo k B /\
   intact d r (S m) (wideMarker d r m) /\ runsZ (dP d) w R=secondTail k C B.
Local Transparent rearAfter.
Theorem second_base n C R c :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in
 6<=k -> lin3e548_cut.firstOver k C ->
 beforeTwo n R c -> firstTest d r 1 (S m) x ->
 exists dst,c -[tm]->+ dst /\ withBase n C (rowBase k R) dst.
Proof.
 intros k d r m x K F (z & Start & Row) Pay.
 destruct (final_bounds k C K F) as [J L]. fold m x in J,L.
 pose proof (computed_second k K) as X.
 destruct (proj1 (second_loss k x K X)) as (Lv & Pos & _ & (Low & _) & _).
 assert (V:viable d r) by exact (conj Lv (conj (regPL k 2 ltac:(lia)) (conj Pos Low))).
 pose proof (proj1 (proj2 (extend_second k x K X))) as A.
 pose proof (proj2 (first_iff d r x V A) (Pay (le_n_S _ _ J))) as Fit.
 pose proof (Nat.Div0.mul_div_le x 2) as Half.
 pose proof (keep_later d r x (x/2) 1 V eq_refl A (later_second k x K X) ltac:(lia)
   Fit (forced_fit _ _ _ A Fit) (second_marks k x K X)) as Ready.
 set (B:=rowBase k R).
 assert (Base:startTwo k B) by exact (slot_start k R z [] Row).
 assert (Old:kept d r x (x/2) R z B) by exact (keep_slots d r x R z [] Row).
 assert (Begin:extended n m C R x z c).
 { unfold extended. rewrite (proj2 (Nat.leb_le _ _) J). exact Start. }
 set (t:=m-x). assert (E:x+t=m) by (unfold t;lia).
 destruct (run_kept (extended n m C) d r x (x/2) R z c B (S m) t
   (extended_split n m C) (extended_walk n m C K F L) V A (second_lined k K) Ready Begin Old ltac:(lia))
   as (Y & v & mid & Run & H & I).
 destruct (Ready t) as (M & G & U & Digit & Land).
 rewrite E in M,G,U,Digit,Land,H,I.
 destruct (turn_kept _ _ _ _ _ _ _ V A (second_lined k K) Land I M G U Digit)
   as (W & pre & T & post & Eq & Act & S0 & Out).
 pose proof (extended_split n m C Y m v mid W pre H Eq) as Enter.
 unfold extended in Enter. rewrite Nat.leb_refl in Enter.
 destruct (last_walk n C W pre mid post T K F Enter Act) as (dst & Path & End).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|].
 exists T,post. split;[exact End|]. split;[exact Base|]. split;[exact S0|].
 unfold secondTail. fold k d r m x t. cbn [rearAfter]. rewrite E. exact Out.
Qed.
End lin3e730_pass.

Module lin3e766_roll.
Import List lin3e41_tow lin3e323_base lin3e570_row lin3e594_prefix lin3e666_tail lin3e674_clock lin3r_rules lin3e20_zone lin3e227_upper lin3e551_read
 lin3e257_budget lin3e647_price lin3e695_edge lin3e729_slots lin3e729_row lin3e716_iter lin3e732_parent lin3e766_growth lin3e766_turn.
Local Opaque tollL lin3e9_unit.KR lin3e573_order.valueAt passGaps rowIn lin3e9_unit.AP rowPrice.
Definition retryTest d r (_ m u:nat) :=
 u<m -> u mod 2=1 \/ (tollL (dP d)<=rowPrice d r u)%Z.
Definition afterPasses d r u h m B :=
 trailRuns (passGaps d r m (savedCount d r u h (m-u)))
   (rearAfter d r u h (m-u) B).
Definition returnedRuns d r u m (v:fields) T :=
 let P:=dP d in let x:=rowPrice d r u in
 let normal:=afterPasses d r u (u/2) m (slotRuns P v T) in
 if andb (u <? m) (x <? tollL P)%Z then
   let '(_,G,_,b):=v in
   afterPasses d r (S u) (u/2) m (spareRear d x G (runsB P b T))
 else normal.
Definition clearA u (v:fields) :=
 u mod 2=1 -> exists j G b,v=(j,G,None,b).
Lemma apply_spare A d r i u m z R c j G b :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> readyRow d r i u m -> (dM d<rowPrice d r u<tollL P)%Z ->
 A R u z c -> present d r u z -> visible z=(j,G,None,b) ->
 exists dst,c -[tm]->* dst /\
 A (afterPasses d r (S u) (u/2) m (spareRear d (rowPrice d r u) G (runsB P b T))) m [] dst.
Proof.
 intros P T Flex Walk U Ready Price Start Pres View.
 destruct (Ready U) as (V & L & Rap & Long & Line & Dig).
 destruct (spare_room _ _ _ _ _ _ _ V Pres View) as [Min Room].
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View in Old. fold P T in Old.
 set (Y:=runsB P b T).
 destruct (spare_turn d r u G Y V Rap Long Line Dig (proj1 Old) Min Room Price)
    as (w & tail & Act & Kept).
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[G],None,None)] Y).
 { unfold P at 1. rewrite (proj2 Old). cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ U (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig (proj1 Price)) as Later.
 destruct (run_kept A d r (S u) (u/2) tail w mid _ m (m-S u)
    Flex Walk V Rap Line Later Next Kept ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
Theorem roll_retry A d r i u m z R c :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 priceStop d r m u -> readyRow d r i u m -> retryTest d r i m u ->
 A R u z c -> present d r u z -> clearA u (visible z) ->
 exists dst,c -[tm]->* dst /\ A (returnedRuns d r u m (visible z) T) m [] dst.
Proof.
 intros P T Flex Walk Stop Ready Pay Start Pres Clear.
 destruct Stop as (U & Loss & _). unfold returnedRuns. fold P.
 pose proof (clock_keep d r u z R Pres) as Keep. fold P T in Keep.
 destruct (Nat.ltb_spec u m) as [J|J];cbn [andb].
 - destruct (Z.ltb_spec (rowPrice d r u) (tollL P)) as [Short|Enough].
   + specialize (Pay J). fold P in Pay.
     destruct (Clear ltac:(lia)) as (j & G & b & View). rewrite View.
     exact (apply_spare A d r i u m z R c j G b Flex Walk J Ready ltac:(fold P;lia) Start Pres View).
   + destruct (Ready J) as (V & L & Rap & Long & Line & Dig).
     pose proof (proj2 (first_iff d r u V Rap) Enough) as Fit.
     pose proof (keep_later d r u (u/2) i V L Rap Long
       ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)
       Fit (forced_fit _ _ _ Rap Fit) Dig) as Next.
     destruct (run_kept A d r u (u/2) R z c _ m (m-u) Flex Walk V Rap Line Next Start Keep ltac:(lia))
       as (Y & post & dst & Run & End & I).
     replace (u+(m-u)) with m in End,I by lia.
     exists dst. exact (conj Run (Flex _ _ _ _ _ [] End (proj2 I))).
 - assert (u=m) by lia. subst m. unfold afterPasses. rewrite Nat.sub_diag.
   exists c. split;[apply evstep_refl|]. exact (Flex _ _ _ _ _ [] Start (proj2 Keep)).
Qed.
End lin3e766_roll.

Module lin3e766_view.
Import List lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3r_rules lin3e20_zone lin3e635_stream lin3e551_read lin3e257_budget lin3e565_seed
 lin3e647_price lin3e565_tail lin3e729_quiet lin3e729_caller lin3e729_row lin3e732_parent lin3e766_roll.
Local Opaque lin3e227_upper.tollL lin3e9_unit.KR lin3e573_order.valueAt lin3e594_prefix.passGaps lin3e9_unit.AP rowPrice returnedRuns rowIn
 lin3e584_row.profile lin3e584_plan.amount.
Lemma odd_fields d r v u j G :
 v mod 2=1 -> v<=u<=v+3 ->
 clearA u (advanceFields d r v (u-v) (j,G,None,None)).
Proof.
 intros A L B.
 pose proof (Nat.div_mod v 2 ltac:(lia)). pose proof (Nat.div_mod u 2 ltac:(lia)).
 assert (E:u-v=0 \/ u-v=2) by lia.
 destruct E as [->| ->];cbn [advanceFields localNext];eexists; eexists; eexists; reflexivity.
Qed.
Lemma odd_base d r u : 9<=u -> clearA u (returnFields d r u).
Proof.
 intros L. unfold returnFields. apply odd_fields;[unfold thirdDate;rewrite Nat.add_mod by lia;replace (4*thirdLength u) with (2*thirdLength u*2) by lia;rewrite Nat.mod_mul by lia;reflexivity|exact (lin3e565_tail.third_tail _ L)].
Qed.
Definition retryRow d r u m T :=
 returnedRuns d r u m (returnFields d r u) T.
Theorem retry_row A d r i u m R z c w :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 9<=u -> priceStop d r m u -> readyRow d r i u m -> retryTest d r i m u ->
 A R u z c -> returnedRow d r u z w ->
 exists dst,c -[tm]->* dst /\
 A (retryRow d r u m (runsZ (Pnx (dP d)) w R)) m [] dst.
Proof.
 intros Flex Walk U Stop Ready Pay Start (Pres & View & Tail).
 pose proof (roll_retry A d r i u m z R c Flex Walk Stop Ready Pay Start Pres
   ltac:(rewrite View;exact (odd_base d r u U))) as Run.
 rewrite View,Tail in Run. exact Run.
Qed.
End lin3e766_view.

Module lin3e767_resume.
Import List lin3e41_tow lin3e570_row lin3e20_zone lin3e766_roll lin3e767_walk.
Local Opaque lin3e227_upper.tollL lin3e9_unit.KR lin3e573_order.valueAt lin3e594_prefix.passGaps rowIn lin3e9_unit.AP rowPrice.
Definition afterPaid d r u m g T :=
 let P:=dP d in
 afterPasses d r (S u) (u/2) m (runsZ P [spentSlot P (rowPrice d r u) g] T).
End lin3e767_resume.

Module lin3e768_prior.
Import List lin3e41_tow lin3e42_fast lin3e570_row lin3e525_tick lin3e288_reserve lin3e230_cost lin3e288_class lin3e565_seed lin3e570_block
 lin3e565_tail lin3e729_caller lin3e577_block lin3e549_fee lin3e566_stream lin3e566_core lin3e570_slots lin3e630_odd.
Local Opaque lin3e584_row.profile lin3e584_plan.amount rowPrice rowGap sentAt feeAt.
Definition threePaid d r h :=
 forall u,localDate (S h)<=u<localDate (S h)+3 -> rowFund d r u.
Lemma extend_ready d r h :
 let u:=localDate (S h) in
 RegA (dP d) -> widePaid d r h -> threePaid d r h ->
 (0<=rowPrice d r (u+3))%Z ->
 rowReady d r h /\ (0<=thirdGap (dP d) (savedAt d r u (rowGap d r h)))%Z.
Proof.
 intros u R A F X. pose proof (wide_lv _ _ _ A) as D.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (wide_rich _ _ _ R A) as G.
 unfold threePaid in F. fold u in F.
 pose proof (proj1 (price_bounds _ _ _ (F u ltac:(lia)))) as P0.
 pose proof (price_bounds _ _ _ (F (S u) ltac:(lia))) as P1.
 pose proof (proj1 (price_bounds _ _ _ (F (S (S u)) ltac:(lia)))) as P2.
 split.
 - split;[exact D|]. split;[exact R|]. split;[exact (wide_prices _ _ _ A)|].
   rewrite <-step_core by exact L. split;[|exact G].
   destruct (row_diagonal d r (S h) L) as (B & C & E & H).
   unfold payable4. cbv zeta. rewrite <-B,<-C,<-E,<-H.
   exact (conj P0 (conj P1 (conj P2 X))).
 - unfold savedAt. apply rich_gap;[exact R|exact G|exact P0|].
   pose proof (max_width _ D). lia.
Qed.
Lemma date_three h : thirdDate h=localDate (S h).
Proof. unfold thirdDate,localDate. lia. Qed.
Lemma phase_three d r y :
 let h:=thirdLength y in let u:=thirdDate h in
 y=u+3 ->
 returnFields d r y=((u+3)/2,sixGap (dP d),Some (feeAt d r u),Some (savedAt d r u (rowGap d r h))).
Proof.
 intros h u H. unfold returnFields. cbv zeta. fold h u.
 replace (y-u) with 3 by lia. apply odd_slots.
 unfold u,thirdDate. rewrite Nat.add_mod by lia.
 replace (4*h) with (2*h*2) by lia. rewrite Nat.mod_mul by lia. reflexivity.
Qed.
End lin3e768_prior.

Module lin3e771_walk.
Import List lin3e41_tow lin3e318_three lin3e570_row lin3e664_solid lin3e766_roll lin3e716_turn lin3e103_asc lin3e20_zone lin3e672_lean lin3e716_rear
 lin3e716_iter lin3e664_prefix lin3e695_drop lin3e594_prefix lin3e544_head lin3e530_ledger lin3e573_order lin3e316_wide.
Local Opaque lin3e227_upper.tollL lin3e9_unit.KR valueAt passGaps rowIn lin3e9_unit.AP rowPrice.
Lemma walk_flat P x pre R post T A B :
 A=runsZ P pre R -> runsZ P post T=B ->
 walks P x pre R post T -> walks P x [] A [] B.
Proof.
 intros -> <- H. unfold walks,AscW,AscWR,denZ. cbn [runsZ]. exact H.
Qed.
Local Transparent valueAt.
Lemma saved_start d r u :
 viable d r -> rapid d -> (forall i,i<u -> (rowPrice d r i<=dM d)%Z) ->
 intact d r u (u/2).
Proof.
 intros (D & A & C & _) (_ & _ & _ & Cap & _) Old.
 unfold intact,solid,saved,ledger,tagged.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (Nat.div_mod u 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 assert (J:i<=(u-1)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (Nat.Div0.mul_div_le (u-1) 2).
 pose proof (mark_order d r (u-1) i (u-1) ((u-1)/2) D C ltac:(lia) ltac:(lia) (le_n _) J) as M.
 change (valueAt d r (u-1) i<=rowPrice d r (u-1))%Z in M.
 pose proof (Old (u-1) ltac:(lia)). pose proof (proj2 (proj2 (wide_bounds _ A))).
 unfold valueAt in M. lia.
Qed.
Lemma next_pass d r u m b B :
 viable d r -> rapid d -> linedUp d -> u<=b -> intact d r u m ->
 (forall t,canKeep d r (u+t) (savedCount d r u m t)) ->
 walks (dP d) (rowIn d r b) [] (afterPasses d r u m b B) [] (afterPasses d r u m (S b) B).
Proof.
 intros V Rap Line J Initial Keep.
 assert (E:u+(b-u)=b) by lia.
 specialize (Keep (b-u)). rewrite E in Keep. destruct Keep as (M & Fit & F & Dig & Permit).
 assert (I:intact d r b (savedCount d r u m (b-u))).
 { destruct (b-u) as [|t] eqn:U.
   - replace b with u by lia. exact Initial.
   - cbn [savedCount]. replace b with (S (u+t)) by lia. exact (proj1 (proj2 (usable _ _ (u+t) V))). }
 assert (Old:kept d r b (savedCount d r u m (b-u)) (afterPasses d r u m b B) [] (rearAfter d r u m (b-u) B))
   by exact (conj I eq_refl).
 destruct (turn_kept _ _ _ _ _ _ _ V Rap Line Permit Old M Fit F Dig)
   as (Y & pre & T & post & Eq & Act & End).
 refine (walk_flat _ _ _ _ _ _ _ _ Eq _ Act).
 unfold afterPasses. replace (S b-u) with (S (b-u)) by lia.
 cbn [savedCount rearAfter]. rewrite E. exact (proj2 End).
Qed.
End lin3e771_walk.

Module lin3e771_retry.
Import List lin3e41_tow lin3e318_three lin3e570_row lin3e659_bound lin3e227_upper lin3e647_price lin3e729_row lin3e766_growth lin3e766_roll
 lin3e766_view lin3e672_lean lin3e716_iter lin3e664_prefix lin3e695_edge lin3e771_walk lin3e729_caller.
Local Opaque tollL lin3e9_unit.KR lin3e573_order.valueAt lin3e594_prefix.passGaps rowIn lin3e9_unit.AP rowPrice.
Lemma extend_stop d r m u :
 rapid d -> priceStop d r m u -> (tollL (dP d)<=rowPrice d r m)%Z ->
 priceStop d r (S m) u.
Proof.
 intros (_ & _ & _ & B & C & _) (J & Loss & H) Price.
 split;[lia|]. split;[right|exact H]. destruct Loss as [->|L];lia.
Qed.
Theorem retry_more d r i u m T :
 priceStop d r (S m) u -> readyRow d r i u (S m) -> u<=m ->
 (tollL (dP d)<=rowPrice d r m)%Z ->
 walks (dP d) (rowIn d r m) [] (retryRow d r u m T) [] (retryRow d r u (S m) T).
Proof.
 intros (_ & Loss & Old) Ready J Price.
 destruct (Ready ltac:(lia)) as (V & L & Rap & Long & Line & Dig).
 unfold retryRow,returnedRuns.
 destruct (Z.ltb_spec (rowPrice d r u) (tollL (dP d))) as [Short|Enough].
 - assert (E:u<m) by (destruct (Nat.eq_dec u m) as [->|N];lia).
   rewrite (proj2 (Nat.ltb_lt u m) E),(proj2 (Nat.ltb_lt u (S m)) ltac:(lia)).
   destruct (returnFields d r u) as [[[j G] a] b]. cbn [andb].
   apply (next_pass _ _ _ _ _ _ V Rap Line E).
   + destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
     destruct (lt_dec (wideMarker d r u) (u/2)) as [F|F].
     * pose proof (proj1 (first_iff d r u V Rap) (or_introl F)). lia.
     * replace (u/2) with (wideMarker d r u) by lia. exact Good.
   + apply (restart_visits d r i u V L Rap Long Dig).
     change (dM d<rowPrice d r u)%Z. destruct Loss;lia.
 - rewrite !Bool.andb_false_r.
   pose proof (proj2 (first_iff d r u V Rap) Enough) as Fit.
   apply (next_pass _ _ _ _ _ _ V Rap Line J (saved_start d r u V Rap Old)).
   exact (keep_later d r u (u/2) i V L Rap Long ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)
      Fit (forced_fit _ _ _ Rap Fit) Dig).
Qed.
End lin3e771_retry.

Module lin3e772_clock.
Import List lin3e41_tow lin3e550_first lin3e525_tick lin3e565_seed lin3e566_law lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin
 lin3e572_real lin3e554_source lin3e573_guard lin3e572_depth lin3e597_link lin3e566_stream lin3e566_core lin3e570_slots lin3e768_prior lin3e566_weight
 lin3e577_block lin3e584_row lin3e584_plan lin3e570_row lin3e570_block lin3e572_step lin3e574_hit.
Local Opaque profile amount rowPrice rowGap feeAt Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat
 N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv
 lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL
 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Lemma final_group k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 let h:=thirdLength y in let t:=thirdDate h in
 6<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x -> y=t+3 ->
 (0<=rowPrice d r y)%Z ->
 forall i,i<=h -> rowReady d r i.
Proof.
 intros d r h t K X Y J E Band.
 destruct (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 assert (A:widePaid d r h) by exact (Pay _ (le_n _)).
 assert (D:t=localDate (S h)) by apply date_three.
 assert (F:threePaid d r h).
 { intros i I. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) ltac:(lia)). }
 assert (Pos:(0<=rowPrice d r y)%Z) by exact Band.
 assert (Eq:y=localDate (S h)+3) by lia.
 destruct (extend_ready d r h Size A F ltac:(rewrite <-Eq;exact Pos)) as [Ready Room].
 intros i I. destruct (Nat.eq_dec i h) as [->|N];[exact Ready|].
 assert (Succ:S i<=h) by lia.
 exact (wide_ready d r i Size (Pay i I) (Pay (S i) Succ)).
Qed.
Import lin3e771_clock.
Local Transparent lin3e570_row.rowIn amount.
Lemma last_input k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 let h:=thirdLength y in let t:=thirdDate h in
 6<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x -> y=t+3 ->
 (0<=rowPrice d r y)%Z ->
 further (dP d) (rowPrice d r y) (feeAt d r t) (savedAt d r t (rowGap d r h)) =
 rowIn (profile k 0) (amount k 0) h.
Proof.
 intros d r h t K X Y J E Band.
 pose proof (final_group k x y K X Y J E Band) as Ready.
 replace (rowPrice d r y) with (rowPrice d r (t+3)) by now rewrite <-E.
 change (sentAt d r t (rowGap d r h)=rowIn (profile k 0) (amount k 0) h).
 unfold t. rewrite date_three,sent_gap by exact (proj1 (proj2 (proj1 (Ready h (le_n _))))).
 change (rowSend d r h=rowIn (profile k 0) (amount k 0) h).
 rewrite (stream_law d r h Ready).
 destruct (fourth_relation k x y K X Y) as [_ [B C]].
 unfold rowIn,childTerm. rewrite B,C. fold d.
 assert (E0:amount k 0=nextBase d r).
 { change (nextBase (highD k) (thirdValue k 0)=nextBase (highD k) (nextBase (secondD k) (initialUpper k))).
   now rewrite (start_regular k x ltac:(lia) X). }
 now rewrite E0.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K
 lin3e83_law.pK lin3e223_place.upperP.
End lin3e772_clock.

Module lin3e774_single.
Import List lin3e41_tow lin3e323_base lin3e525_tick lin3e570_row lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e666_tail lin3e674_clock
 lin3e716_rear lin3r_rules lin3e20_zone lin3e34_tr lin3e227_upper lin3e551_read lin3e695_edge lin3e729_row lin3e716_iter lin3e732_parent
 lin3e558_quiet lin3e766_growth lin3e767_walk lin3e767_resume lin3e774_inside lin3e774_walk.
Local Opaque tollL lin3e9_unit.KR lin3e573_order.valueAt passGaps rowIn lin3e9_unit.AP rowPrice.
Theorem train_single A d r i u m z R c j g :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> readyRow d r i u m -> (dM d<x<tollL P)%Z ->
 trainPrice d x -> (MRof P x<=Z.of_N g-4)%Z ->
 A R u z c -> present d r u z -> visible z=(j,sixGap P,Some g,None) ->
 exists dst,c -[tm]->* dst /\ A (afterPaid d r u m g T) m [] dst.
Proof.
 intros P T x Flex Walk U Ready Price Band Room Start Pres View.
 destruct (Ready U) as (V & L & Rap & Long & Line & Dig).
 pose proof (proj2 Pres) as Stock. unfold stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj1 (proj2 Stock)).
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View in Old. fold P T in Old.
 pose proof (train_walk d r u z g T V Long Dig Pres Band W Room) as Act.
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[sixGap P],Some g,None)] T).
 { unfold P at 1. rewrite (proj2 Old). cbn [runsZ]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ U (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig (proj1 Price)) as Later.
 set (w:=spentSlot P x g).
 assert (Keep:kept d r (S u) (u/2) T
   [(passGaps d r (S u) (u/2)++fst (fst w),None,snd w)] (runsZ P [w] T)).
 { split.
   - destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
     destruct (lt_dec (wideMarker d r u) (u/2)) as [J|J].
     + pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as B.
       change (tollL P<=x)%Z in B. lia.
     + replace (u/2) with (wideMarker d r u) by lia. exact Good.
   - cbn [runsZ]. rewrite split_trail. unfold w,spentSlot. reflexivity. }
 destruct (run_kept A d r (S u) (u/2) T _ mid _ m (m-S u)
    Flex Walk V Rap Line Later Next Keep ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
End lin3e774_single.

Module lin3e786_clock.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3e636_ports lin3e221_loop lin3e437_six lin3e548_cut
 lin3e554_source lin3e668_law lin3e668_wrap lin3e650_root lin3e676_late lin3e720_land.
Local Opaque lin3e573_order.valueAt lin3e227_upper.tollL lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt
 lin3h17_e546_gate.rootLimit lin3e653_start.horizonX finalCall secondD initialUpper rowPrice.
Definition arrived n C B c :=
 let d:=secondD (level n) in
 exists R w,landed n C R w c /\ runsZ (dP d) w R=B.
Definition endClock n C src : visitState :=
 let k:=level n in let d:=secondD k in let m:=finalCall C in
 fun R j t c =>
 if j<=?m then src -[tm]->* c /\ callerState n [] d (initialUpper k) R j t c
 else src -[tm]->+ c /\ arrived n C (runsZ (dP d) t R) c.
Lemma end_flexible n C src :
 flexible (dP (secondD (level n))) (endClock n C src).
Proof.
 intros R j t c T w. unfold endClock. destruct (j<=?finalCall C).
 - intros [Path Start] Eq. exact (conj Path (clock_flexible _ _ _ _ _ _ _ _ _ _ Start Eq)).
 - intros A Eq. rewrite <-Eq. exact A.
Qed.
Lemma end_walking n C src :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 6<=k -> lin3e548_cut.firstOver k C ->
 walkingVisits (dP d) (rowIn d r) (S (finalCall C)) (endClock n C src).
Proof.
 intros k d r K F R j t c w T M. unfold endClock. set (m:=finalCall C) in *.
 rewrite (proj2 (Nat.leb_le j m) ltac:(lia)).
 intros [Path Start] Act. destruct (Nat.leb_spec0 (S j) m) as [L|L].
 - pose proof (proj2 (final_bounds k C K F)) as B.
   assert (A:extended n m C R j t c).
   { unfold extended. rewrite (proj2 (Nat.leb_le j m) ltac:(lia)). exact Start. }
   destruct (extended_walk n m C K F B R j t c w T M A Act) as (dst & Run & At).
   unfold extended in At. rewrite (proj2 (Nat.leb_le _ _) L) in At.
   exists dst. exact (conj Run (conj (evstep_trans _ _ _ _ Path (progress_evstep _ _ _ Run)) At)).
 - assert (j=m) by lia. subst j.
   destruct (last_walk n C R t c w T K F Start Act) as (dst & Run & At).
   exists dst. split;[exact Run|]. split;[exact (evstep_progress_trans _ _ _ _ Path Run)|].
   exists T,w. exact (conj At eq_refl).
Qed.
End lin3e786_clock.

Module lin3e786_ready.
Import lin3e34_tr lin3e41_tow lin3e570_row lin3e437_six lin3e554_source lin3e650_second lin3e658_lower lin3e665_early lin3e695_line lin3e695_low
 lin3e38_lvl lin3e42_fast lin3e550_first lin3e565_seed lin3e565_tail lin3e570_block lin3e564_request lin3e570_ready lin3e596_link lin3e647_price
 lin3e729_row lin3e767_fund lin3e772_rich lin3e774_inside.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e544_head.rootShape
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e653_start.horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter
 initialUpper rowPrice.
Lemma second_ready k x m :
 let d:=secondD k in let r:=initialUpper k in
 6<=k -> firstPrice k x -> x<=m -> priceStop d r (S m) x /\ readyRow d r 1 x (S m).
Proof.
 intros d r K X L.
 destruct (proj1 (second_loss k x K X)) as (Lv & Pos & _ & (Low & _) & Fail).
 split.
 - split;[lia|]. split;[right;exact Fail|].
   intros i I. exact (proj2 (price_bounds _ _ _ (regular_paid3 k x i ltac:(lia) X I))).
 - intro J.
   split;[exact (conj Lv (conj (regPL k 2 ltac:(lia)) (conj Pos Low)))|].
   split;[reflexivity|].
   split;[exact (proj1 (proj2 (extend_second k x K X)))|].
   exact (conj (later_second k x K X) (conj (second_lined k K) (second_marks k x K X))).
Qed.
Lemma second_room k x :
 let d:=secondD k in let r:=initialUpper k in
 6<=k -> firstPrice k x -> x=S (thirdDate (thirdLength x)) ->
 trainPrice d (rowPrice d r x) ->
 (MRof (dP d) (rowPrice d r x)<=Z.of_N (slotFee d r x)-4)%Z.
Proof.
 intros d r K X H Band.
 destruct (regular_link k x (riseHeight k+3) ltac:(lia) X (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 refine (full_paid _ _ _ _ (regA_PL k 2 ltac:(lia)) (block_rich _ _ _ Size (Pay _ (le_n _))) _
   (proj2 (train_limits d _ (regPL k 2 ltac:(lia)) Band))).
 exact (proj1 (price_bounds _ _ _ (regular_paid3 k x (thirdDate (thirdLength x)) ltac:(lia) X ltac:(lia)))).
Qed.
End lin3e786_ready.

Module lin3e786_odd.
Import lin3r_rules lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start lin3e729_inner lin3e550_first lin3e766_view
 lin3e786_clock lin3e786_ready.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e544_head.rootShape
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit horizonX finalCall lin3e716_iter.rearAfter initialUpper
 lin3e570_row.rowPrice retryRow lin3e774_inside.trainPrice.
Theorem odd_arrival n C R c :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in
 6<=k -> lin3e548_cut.firstOver k C -> beforeTwo n R c ->
 x mod 2=1 ->
 exists dst,c -[tm]->+ dst /\ arrived n C (retryRow d r x (S m) R) dst.
Proof.
 intros k d r m x K F (z & Start & Row) Odd.
 pose proof (proj1 (final_bounds k C K F)) as J. fold m x in J.
 pose proof (computed_second k K) as X. fold x in X.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 destruct (second_ready k x m K X J) as [Stop Ready].
 assert (Begin:endClock n C c R x z c).
 { unfold endClock. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct (retry_row _ d r 1 x (S m) R z c [] (end_flexible _ _ _) (end_walking _ _ _ K F)
   ltac:(lia) Stop Ready (fun _=>or_introl Odd) Begin Row) as (dst & _ & Out).
 unfold endClock in Out. fold m in Out.
 rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. exists dst. exact Out.
Qed.
End lin3e786_odd.

Module lin3e786_one.
Import lin3r_rules lin3e41_tow lin3e227_upper lin3e570_row lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start
 lin3e729_inner lin3e565_seed lin3e565_tail lin3e767_resume lin3e767_fund lin3e774_inside lin3e774_single lin3e786_clock lin3e786_ready.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL lin3e544_head.rootShape lin3e558_idle.rootStock
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit horizonX finalCall lin3e716_iter.rearAfter initialUpper rowPrice afterPaid trainPrice.
Theorem one_arrival n C R c :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let y:=rowPrice d r x in
 6<=k -> lin3e548_cut.firstOver k C -> beforeTwo n R c ->
 x=S (thirdDate (thirdLength x)) -> (y<tollL (dP d))%Z -> trainPrice d y ->
 exists dst,c -[tm]->+ dst /\ arrived n C (afterPaid d r x (S m) (slotFee d r x) R) dst.
Proof.
 intros k d r m x y K F (z & Start & Pres & View & Tail) Phase Cheap Band.
 pose proof (proj1 (final_bounds k C K F)) as J. fold m x in J.
 pose proof (computed_second k K) as X. fold x in X.
 destruct (second_ready k x m K X J) as [Stop Ready].
 assert (Price:(dM d<y<tollL (dP d))%Z).
 { split;[destruct (proj1 (proj2 Stop));[lia|assumption]|exact Cheap]. }
 assert (Begin:endClock n C c R x z c).
 { unfold endClock. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 fold k d r x in View. rewrite (phase_one d r x Phase) in View.
 destruct (train_single _ d r 1 x (S m) z R c _ _ (end_flexible _ _ _) (end_walking _ _ _ K F)
    ltac:(lia) Ready Price Band (second_room k x K X Phase Band) Begin Pres View) as (dst & _ & Out).
 rewrite Tail in Out. unfold endClock in Out. fold m in Out.
 rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. exists dst. exact Out.
Qed.
End lin3e786_one.

Module lin3e786_rear.
Import lin3e41_tow lin3e227_upper lin3e570_row lin3e659_bound lin3e664_prefix lin3e716_iter lin3e437_six lin3e548_cut lin3e554_source lin3e668_law
 lin3e653_start lin3e695_edge lin3e716_fields lin3e729_caller lin3e766_roll lin3e766_view lin3e786_ready.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt
 lin3h17_e546_gate.rootLimit horizonX finalCall rearAfter initialUpper rowPrice retryRow lin3e774_inside.trainPrice.
Lemma low_rear k C B :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 let m:=finalCall C in
 6<=k -> lin3e548_cut.firstOver k C -> (rowPrice d r x<tollL (dP d))%Z ->
 secondRear k C (afterPasses d r (S x) (x/2) (S m) B).
Proof.
 intros d r x m K F Cheap.
 pose proof (proj1 (final_bounds k C K F)) as J. fold x m in J.
 destruct (second_ready k x m K (computed_second k K) J) as [_ Ready].
 destruct (Ready ltac:(lia)) as (V & _ & Rap & _).
 assert (S0:savedCount d r (S x) (x/2) (S m-S x)=wideMarker d r m).
 { rewrite Nat.sub_succ. destruct (m-x) eqn:E.
   - replace m with x by lia.
     cbn [savedCount].
     pose proof (proj1 (usable d r x V)) as U.
     destruct (lt_dec (wideMarker d r x) (x/2)) as [L|L];[|lia].
     pose proof (proj1 (first_iff d r x V Rap) (or_introl L)). lia.
   - cbn [savedCount]. replace (S x+n) with m by lia. reflexivity. }
 split;[exact (proj1 (proj2 (usable d r m V)))|].
 unfold afterPasses. rewrite S0. eexists. reflexivity.
Qed.
Local Transparent retryRow.
Lemma odd_rear k C R :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 let m:=finalCall C in
 6<=k -> lin3e548_cut.firstOver k C -> (rowPrice d r x<tollL (dP d))%Z ->
 secondRear k C (retryRow d r x (S m) R).
Proof.
 intros d r x m K F Cheap.
 pose proof (proj1 (final_bounds k C K F)) as J. fold x m in J.
 unfold retryRow,returnedRuns.
 rewrite (proj2 (Nat.ltb_lt x (S m)) ltac:(lia)),(proj2 (Z.ltb_lt _ _) Cheap).
 cbn [andb]. destruct (returnFields d r x) as [[[j G] a] b].
 exact (low_rear k C _ K F Cheap).
Qed.
End lin3e786_rear.

Module lin3e786_switch.
Import lin3r_rules lin3e41_tow lin3e227_upper lin3e570_row lin3e695_turn lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law
 lin3e653_start lin3e716_fields lin3e720_second lin3e729_inner lin3e565_seed lin3e565_tail lin3e767_resume lin3e730_pass lin3e766_view lin3e767_fund
 lin3e774_inside lin3e786_clock lin3e786_one lin3e786_odd lin3e786_rear.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL lin3e544_head.rootShape lin3e558_idle.rootStock
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit horizonX finalCall lin3e716_iter.rearAfter initialUpper rowPrice retryRow afterPaid trainPrice.
Definition secondToll k :=
 let d:=secondD k in
 (tollL (dP d)<=?rowPrice d (initialUpper k) (horizonX k))%Z.
Definition secondTest k :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 secondToll k=false ->
 x mod 2=1 \/ (x=S (thirdDate (thirdLength x)) /\ trainPrice d (rowPrice d r x)).
Definition secondOut k C R :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 let b:=S (finalCall C) in
 if secondToll k then secondTail k C (rowBase k R)
 else if x mod 2 =? 1 then retryRow d r x b R
 else afterPaid d r x b (slotFee d r x) R.
Lemma toll_exact k C :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 6<=k -> lin3e548_cut.firstOver k C ->
 (secondToll k=true <-> firstTest d r 1 (S (finalCall C)) x).
Proof.
 intros d r x K F. unfold secondToll,firstTest. rewrite Z.leb_le.
 pose proof (proj1 (final_bounds k C K F)) as J. fold x in J.
 split;[intros A _;exact A|intro A;exact (A ltac:(lia))].
Qed.
Theorem second_switch n C R c :
 let k:=level n in let T:=secondOut k C R in
 6<=k -> lin3e548_cut.firstOver k C -> beforeTwo n R c -> secondTest k ->
 exists dst,c -[tm]->+ dst /\ arrived n C T dst /\ secondRear k C T /\
    (secondToll k=true -> withBase n C (rowBase k R) dst).
Proof.
 intros k T K F Start Guard.
 unfold T,secondOut. destruct (secondToll k) eqn:Pay.
 - destruct (second_base n C R c K F Start (proj1 (toll_exact k C K F) Pay))
     as (dst & Run & Base).
   exists dst. split;[exact Run|]. split;[|split;[|exact (fun _=>Base)]].
   + destruct Base as (U & w & A & _ & _ & Rear). exists U,w. exact (conj A Rear).
   + destruct Base as (U & w & A & _ & Solid & Rear).
     split;[exact Solid|]. unfold secondTail. eexists. reflexivity.
 - specialize (Guard Pay). assert (Cheap:=Pay). unfold secondToll in Cheap. apply Z.leb_gt in Cheap.
   destruct (Nat.eqb_spec (horizonX k mod 2) 1) as [Odd|NotOdd].
   + destruct (odd_arrival n C R c K F Start Odd) as (dst & Run & Out).
     exists dst. split;[exact Run|]. split;[exact Out|].
     split;[exact (odd_rear k C R K F Cheap)|discriminate].
   + destruct Guard as [Odd|[Phase Band]].
     { contradiction. }
     destruct (one_arrival n C R c K F Start Phase Cheap Band) as (dst & Run & Out).
     exists dst. split;[exact Run|]. split;[exact Out|].
     split;[exact (low_rear k C _ K F Cheap)|discriminate].
Qed.
End lin3e786_switch.

Module lin3e786_fields.
Import lin3r_rules lin3e20_zone lin3e34_tr lin3e41_tow lin3e530_ledger lin3e594_prefix lin3e664_solid lin3e221_loop lin3e257_measured lin3e259_index
 lin3e504_hist lin3e514_deficit lin3e548_cut lin3e558_quiet lin3e558_idle lin3e669_origin lin3e669_entry lin3e669_first lin3e671_law lin3e551_read
 lin3e716_fields lin3e720_land lin3e730_pass lin3e729_inner lin3e786_clock lin3e786_switch.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e525_bridge.freeAt
 lin3h17_e546_gate.rootLimit lin3e653_start.horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter slots secondToll secondOut secondTest.
Theorem landed_fields n C c B :
 let k:=level n in let d:=lowD k 3 in let r:=due k 0 in let m:=markerAt 2 C in
 6<=k -> lin3e548_cut.firstOver k C -> arrived n C B c -> secondRear k C B ->
 exists G a b T,(rootFields k C G a b T /\ slots k C=(markerAt 2 C,G,a,b) /\ T=B) /\ intact d r C m /\
 onRoot n T C [lvOf (dP d) (saved d r C m,G,a,b)] c.
Proof.
 intros k d r m K F (R & w & (z & (rs & G & a & b & t & Eq & I & E & O) & Stock & Vis & H & Y) & Rear) Solid.
 subst z. cbn [tl] in Y. subst w. rewrite visible_row in Vis.
 assert (W:saved d r C m=rs).
 { unfold d,r,m. rewrite bottom_writes by (lia || (pose proof (bottom_age k C K F);lia)). exact (eq_sym E). }
 clear E. subst rs. change (runsZ (upstairs k) t R=B) in Rear.
 exists G,a,b,(runsZ (upstairs k) t R). split.
 - split.
   + split;[exact O|]. split.
     * unfold rootStock in Stock. apply lin3e558_quiet.read_stock.
       apply lin3e558_quiet.read_stock in Stock. exact Stock.
     * rewrite Rear. exact Solid.
   + split.
     * symmetry. unfold saved,ledger in Vis. rewrite length_map,length_seq in Vis. exact Vis.
     * exact Rear.
 - split;[exact I|]. apply (root_split n R C _ c _ _ H). reflexivity.
Qed.
Definition atRoot n U dst :=
 let k:=level n in let C:=rootDate k in let T:=secondOut k C U in
 arrived n C T dst /\ secondRear k C T /\
 (secondToll k=true -> withBase n C (rowBase k U) dst).
Theorem to_root n U mid :
 let k:=level n in
 6<=k -> secondTest k -> beforeTwo n U mid ->
 exists dst,mid -[tm]->+ dst /\ atRoot n U dst.
Proof.
 intros k K Test Start.
 exact (second_switch n (rootDate k) U mid K (root_date k K) Start Test).
Qed.
Definition rootBottom k U :=
 let C:=rootDate k in
 let '(_,G,a,b):=slots k C in originalRear k G a b (secondOut k C U).
End lin3e786_fields.

Module lin3e787_seed.
Import lin3r_rules lin3e34_tr lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e594_prefix lin3e661_place lin3e716_rear lin3e221_loop
 lin3e257_measured lin3e259_index lin3e504_hist lin3e525_plan lin3e669_origin lin3e669_entry lin3e669_first lin3e669_place lin3e669_align lin3e671_law
 lin3e716_fields lin3e716_empty lin3e548_count lin3e578_move lin3e670_full lin3e670_initial lin3e695_law lin3e696_last lin3e696_law lin3e716_seed
 lin3e91_chain lin3e9_unit lin3e720_land lin3e786_switch lin3e786_fields.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale tollL rootDate rootLen passGaps slots secondOut rootBottom.
Definition first_dec k C : {rootFirst k C}+{~rootFirst k C}.
Proof.
 unfold rootFirst. cbv zeta.
 destruct (Z_le_dec (tollL (dP (lowD k 3))) (rowPrice (lowD k 3) (due k 0) C)).
 - left;left;assumption.
 - destruct (Nat.eq_dec (C mod 2) 1);
   destruct (Z_lt_dec (AP (dP (lowD k 3))) (rowPrice (lowD k 3) (due k 0) C));tauto.
Defined.
Definition full_dec k C : {rootFull k C}+{~rootFull k C} :=
 Z_le_dec (tollL (dP (lowD k 3))) (valueAt (lowD k 3) (due k 0) C (markerAt 2 C)).
Definition seedAt k U :=
 let C:=rootDate k in let j:=markerAt 2 C in
 let d:=lowD k 3 in let r:=due k 0 in let B:=rootBottom k U in
 if first_dec k C then (C,j,B)
 else if full_dec k C then (S C,j,paidRear d r C j B)
 else let '(_,G,_,b):=slots k C in (S C,S j,extraRear d r C j G b (secondOut k C U)).
Definition placed n U c :=
 let k:=level n in let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 exists u m B R z,seedAt k U=(u,m,B) /\ rootSeed k C u m B /\
 onRoot n R u z c /\ kept d r u m R z B.
Local Transparent rootBottom.
Theorem place_root n U c :
 let k:=level n in 6<=k -> atRoot n U c -> rootCase k (rootDate k) ->
 exists dst,c -[tm]->* dst /\ placed n U dst.
Proof.
 intros k K (Arr & Rear & _) Choice. set (C:=rootDate k) in *.
 pose proof (root_date k K) as F. fold C in F.
 set (d:=lowD k 3). set (r:=due k 0). set (j:=markerAt 2 C).
 destruct (landed_fields n C c _ K F Arr Rear)
   as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out.
 set (B:=originalRear k G a b T).
 assert (E0:rootBottom k U=B).
 { unfold rootBottom. fold C. rewrite Vis,<-Out. reflexivity. }
 pose proof (root_kept d r C j G a b T I) as O.
 unfold placed,seedAt. fold k C j. rewrite E0.
 destruct (first_dec k C) as [X|NotFirst].
 { exists c. split;[apply evstep_refl|].
   exists C,j,B,T,[lvOf (dP d) (saved d r C j,G,a,b)]. split;[reflexivity|]. split;[|exact (conj At O)].
   exists G,a,b,T. split;[exact Fields|]. left. exact (conj X (conj eq_refl (conj eq_refl eq_refl))). }
 assert (Z0:0<C) by (pose proof (bottom_age k C K F);lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 replace (S (C-1)) with C in Room by lia.
 pose proof (proj1 (bottom_ready k K)) as V.
 destruct (first_prefix k C K F) as (J & Size & New & Steps).
 destruct (full_dec k C) as [X|NoPay].
 - destruct (full_last _ _ K X) as [X1|[P E]];[contradiction|].
   pose proof P as Price. unfold rootPays in Price. rewrite E in Price,New,Steps.
   pose proof (install_any d r C j (proj1 V) I Size Steps Price) as Act.
   pose proof (root_split n T C _ c B [(passGaps d r C j,None,None)] At (proj2 O)) as Start.
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   destruct (free_up n (Fb1R (S n)) B C _ _ c Room Start Act) as (dst & Run & End).
   exists dst. split;[exact (progress_evstep _ _ _ Run)|].
   exists (S C),j,(paidRear d r C j B),B,[installed d r C j].
   split;[reflexivity|]. split;[|exact (conj End (keep_paid d r C j B New))].
   exists G,a,b,T. split;[exact Fields|]. right. left.
   exact (conj P (conj E (conj eq_refl (conj eq_refl eq_refl)))).
 - assert (X:rootEmpty k C) by (destruct Choice as [D|[D|D]];[contradiction|contradiction|exact D]).
   rewrite Vis,<-Out. pose proof (phase_blank _ _ _ _ _ (proj1 Fields) (proj1 X)) as Eq. subst a.
   destruct (full_price d r C j V Size (proj2 X) (fun i L=>bottom_land k C C i K F (le_n _) L))
     as [Pay Next].
   destruct (extra_kept d r C j G b T (proj1 V) I Size Pay (proj1 (proj2 Fields)) Next)
      as (w & Act & Preserved).
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   destruct (free_up n (Fb1R (S n)) T C _ _ c Room At Act) as (dst & Run & End).
   exists dst. split;[exact (progress_evstep _ _ _ Run)|].
   exists (S C),(S j),(extraRear d r C j G b T),T,w. split;[reflexivity|]. split;[|exact (conj End Preserved)].
   exists G,(@None N),b,T. split;[exact Fields|]. right. right.
   exact (conj X (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
Qed.
End lin3e787_seed.

Module lin3xv4_visit.
(* A row visited at a price between AP (8 X) and the toll (10.67 X), any row, any date.  No level and no base definition in any statement.
   At its date u the row asks a price x with AP < x < toll at its half marker u/2 : the climber leans there.  The bare gap of the slot becomes: the six gaps P .. K+1, the gap 3(toll-x)+12, a train of size
   K+1 and the rest; the fee and the word behind it are untouched, and so are the rows above.  K is the drop scale of x.
   leanSlot d x v T   : the slot v=(j,G,a,b) after the visit, over the runs T of the rows above
   leanRow d r u m T  : the row at its last date m (first later date S u, saved gaps in front, one paid unit per date)
   lean_room          : what the bare gap G must hold: KR+toll (a big gap: odd dates) or, for a six gap (even dates), no overrun
   lean_turn          : the visit of the date u (lin3xt2_walk.slot_leanG or lin3exi_walk.slot_leanU: one of the two rooms)
   lean_visit         : from the date u to the last date m, for any visit state A *)
Import List lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix
 lin3e659_bound lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e666_tail lin3e674_clock lin3r_rules
 lin3b2_rle lin3e20_zone lin3e34_tr lin3e732_parent lin3e227_upper lin3e551_read lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge
 lin3e257_budget lin3e647_price lin3e729_slots lin3e729_row lin3e729_caller lin3e716_iter lin3e558_quiet lin3e594_pass lin3e664_solid lin3e766_place
 lin3e766_growth lin3e766_turn lin3e766_roll.
Local Opaque rowPrice.
Definition leanSlot (d:ldat) (x:Z) (v:fields) (T:list run) : list run := let P:=dP d in let '(_,G,a,b):=v in
 trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G (fall d x) a b T).
Definition leanRow d r u m T : list run := afterPasses d r (S u) (u/2) m (leanSlot d (rowPrice d r u) (returnFields d r u) T).
Definition lean_room P (x:Z) (G:N) : Prop := (4096<=G)%N /\ (KR P+tollL P<=Z.of_N G)%Z \/ G=sixGap P /\ 976<=P /\ (lin3xe3_num.overrun P x<=0)%Z.
(* At an odd date this is the rear of lin3e766_turn. *)
Local Transparent valueAt.
Theorem lean_turn d r u j G a b T :
 let P:=dP d in let h:=u/2 in let x:=valueAt d r u h in
 viable d r -> rapid d -> durable d r u -> linedUp d -> markedFrom d r u -> intact d r u h -> lean_room P x G -> (AP P<x<tollL P)%Z ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[G],a,b)] T w Y /\ kept d r (S u) h Y w (leanSlot d x (j,G,a,b) T).
Proof.
 intros P h x V A Long Line Dig Old Room E.
 assert (U:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 destruct (lin3e664_prefix.usable d r u V) as (M & Next & Bounds).
 assert (Eq:wideMarker d r u=h).
 { destruct (lt_dec (wideMarker d r u) h) as [J|J];[|unfold h in *;lia].
   pose proof (proj1 (first_iff d r u V A) (or_introl J)) as W. change (tollL P<=x)%Z in W. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:paidSteps d r u h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - exact (Long u i (le_n _) (Nat.lt_le_incl _ _ J) (Bounds i J)). }
 pose proof (proj2 (aligned_drop d x Line (Dig u h (le_n _) (le_n _)) E)) as Drop.
 exists (afterLean d r u h),(lin3xt2_walk.leanRearG P x G (fall d x) a b T). split.
 - destruct Room as [(Mn & Rm)|(-> & Big & Ov)].
   + exact (lin3xt2_walk.slot_leanG d r u h (fall d x) G a b T V Mn Rm U Old Paid E Drop).
   + exact (lin3exi_walk.slot_leanU d r u h (fall d x) a b T V Big U Old Paid E Ov Drop).
 - split;[exact Next|]. unfold afterLean. cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity.
Qed.
Theorem lean_visit A d r i u m R z c :
 let P:=dP d in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A -> u<m -> readyRow d r i u m ->
 (dM d<x)%Z -> (AP P<x<tollL P)%Z -> (u mod 2=0 -> 976<=P /\ (lin3xe3_num.overrun P x<=0)%Z) -> 9<=u ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (leanRow d r u m R) m [] dst.
Proof.
 intros P x Flex Walk U Ready Lo Price Ev U9 Start (Pres & View & Tail).
 destruct (Ready U) as (V & L & Rap & Long & Line & Dig).
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View,Tail in Old. fold P in Old. change (runsZ (Pnx P) [] R) with R in Old.
 unfold leanRow. fold x. destruct (returnFields d r u) as [[[j G] a] b] eqn:F.
 assert (Room:lean_room P x G).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|O].
   - right. destruct (Ev E) as (Big & Ov). split;[|exact (conj Big Ov)].
     destruct (lin3e565_tail.third_tail u U9) as (T1 & T2).
     assert (Pu:u=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) \/ u=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)+3).
     { pose proof (Nat.div_mod_eq u 2) as Du. unfold lin3e565_seed.thirdDate in *. lia. }
     destruct Pu as [Pu|Pu];[rewrite (lin3e767_fund.phase_one d r u Pu) in F|rewrite (lin3e768_prior.phase_three d r u Pu) in F];inversion F;reflexivity.
   - left. assert (O1:u mod 2=1) by (pose proof (Nat.mod_upper_bound u 2 ltac:(lia));lia).
     destruct (lin3e766_view.odd_base d r u U9 O1) as (j1 & G1 & b1 & E1). rewrite F in E1. inversion E1;subst.
     destruct (spare_room _ _ _ _ _ _ _ V Pres View) as [Mn Rm]. fold P in Rm. split;[exact Mn|lia]. }
 destruct (lean_turn d r u j G a b R V Rap Long Line Dig (proj1 Old) Room Price) as (w & tail & Act & Kept).
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[G],a,b)] R).
 { unfold P at 1. rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ U (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig Lo) as Later.
 destruct (run_kept A d r (S u) (u/2) tail w mid _ m (m-S u) Flex Walk V Rap Line Later Next Kept ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
End lin3xv4_visit.
