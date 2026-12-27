(* 12 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import d31_to_e16_pi e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e20_to_ex5_tie e224_to_e483_uniform
 e229_to_e549_four e232_to_e493_land e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e267_to_e581_range e27_to_e28_merge
 e307_to_xi2_seed e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e426_to_f44_endv
 e437_to_e566_core e445_to_i49_final e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e544_to_h24_row e547_to_h17_limit e549_to_i12_two
 e558_to_h89_step e565_to_exv_law e570_to_e617_path e585_to_e684_depth e586_to_e762_edge e601_to_zh2_arm e629_to_e636_short e630_to_e674_lift
 e644_to_e648_wide e645_to_e665_all e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e687_to_x04_spent
 e714_to_x04_gap e732_to_v12_mid e736_to_x05_slot e756_to_i22_rear e764_to_xy4_read e772_to_xu8_three e774_to_xu8_good e774_to_xy4_slot2
 e786_to_v10_fold e83_to_e89_tokj exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows i12_to_w12_guards i24_to_x05_three m1_to_m2_reent
 v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg w22_to_xh1_guard w27_to_xt0_tall x11_to_xt2_root x11_to_xv9_layers xe2_to_xs4_rows xi2_to_xt2_prod
 xi2_to_xu0_walk xs7_to_xw4_visit ya6_one_to_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowV := lin3xu0_state.rowV.
Local Notation Fact := lin3xu0_state.Fact.

Module lin3e649_deep.
Import lin3e617_path lin3e550_first lin3e642_call lin3e643_bridge lin3e639_end.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows clockAt lin3e629_hit.digitAt lin3e540_touch.atDate
 lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund
 lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e584_plan.amount lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e570_row.rowIn lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize frameRows lin3e640_stop.atTen
 lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital lin3e584_row.profile.
Lemma age_window k a x m :
 k=a+7 -> firstPrice k x -> clockAt (frameRows k) m<=x ->
 clockAt (frameRows k) m<atDepth (frameRows k) a 11.
Proof.
 intros E X L. rewrite E in X.
 pose proof (proj1 (last_funded_age _ _ 11 _ (frame_len k) X)). lia.
Qed.
End lin3e649_deep.

Module lin3e651_due.
Import lin3e617_path lin3e41_tow lin3e584_row lin3e584_plan lin3e570_row lin3e642_call lin3e565_seed lin3e597_cut lin3e565_tail lin3e550_first
 lin3e573_guard lin3e601_four lin3e583_block lin3e647_price lin3e648_initial.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall
 lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand
 lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices altitude lin3e626_kind.nextKind lin3e626_kind.nextSize
 lin3e640_stop.atTen lin3e644_drive.depthTests lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper
 lin3e554_guard.upperValue rowFund profile amount rowIn lin3e437_six.secondD rowPrice firstPrice lin3e642_pay.visits_left thirdLength.
Lemma price_due d r u :
 rowRules d r 5 -> (forall i,i<u -> (rowPrice d r i<=dM d)%Z) ->
 forall j,thirdDate j<=u -> routePaid d r j.
Proof.
 intros (_ & _ & F & G & _) B j J.
 apply (G j). intros i I. apply F,B. unfold thirdDate in J. lia.
Qed.
Lemma frame_due k a x y u :
 let d:=profile k 0 in let r:=amount k 0 in let j:=thirdLength u in
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 9<=u -> priceStop d r (thirdLength y) u ->
 clockAt (frameRows k) j<=x /\ due (frameRows k) j.
Proof.
 intros d r j E X Y H [U [_ P]].
 assert (K:7<=k) by lia.
 pose proof (first_links k x y (nextHeight k+3) (PeanoNat.Nat.lt_le_incl _ _ K) X Y (le_n _)) as A.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (third_tail x ltac:(lia)) as R.
 pose proof (proj1 (proj2 Y)) as T.
 pose proof (third_tail u H) as J. fold j in J.
 assert (I0:9<=y).
 { pose proof (Nat.Div0.mul_div_le (y-9) 4).
   change (u<=(y-9)/4) in U. lia. }
 pose proof (third_tail y I0) as Z0.
 unfold frameRows. cbn [clockAt due]. split.
 - unfold thirdDate in *. lia.
 - split.
   + intros i I. apply (link_paid _ _ _ (A 0 ltac:(lia)) i).
     change (i<=thirdLength x). unfold thirdDate in *. lia.
   + split.
     * intros i I. apply (link_paid _ _ _ (A 1 ltac:(lia)) i).
       change (i<=thirdLength y). lia.
     * split;[|exact I]. intros i I.
       apply (price_due d r u (proj1 (initial_rules k a 5 E)) P).
       unfold thirdDate in *. lia.
Qed.
End lin3e651_due.

Module lin3e654_frame.
Import lin3e221_loop lin3e617_path lin3e584_row lin3e584_plan lin3e642_pay lin3e642_call lin3e565_seed lin3e644_transfer lin3e641_seed lin3e639_end
 lin3e649_deep lin3e565_tail lin3e550_first lin3e636_base lin3e650_root lin3e650_last lin3e641_early lin3e650_pair lin3e647_price lin3e648_initial
 lin3e651_due lin3e653_find lin3e653_start lin3e653_site lin3e654_keep lin3e654_pair.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue profile amount lin3e570_row.rowIn lin3e437_six.secondD lin3e570_row.rowPrice firstPrice
 visits_left lin3e570_row.rowFund clockState stamp limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY fourthAge
 lin3e570_row.present.
Theorem pin_frame n a :
 let k:=level n in let D:=frameRows k in let m:=thirdLength (fourthAge k) in
 let d:=profile k 1 in let r:=amount k 1 in
 k=a+7 -> visits_left a<=m /\ clockAt D m<lin3e639_end.atDepth D a 11 /\
 tracked n (fourthSite k) 3 (visitDate D) d r m (callerState n D d r).
Proof.
 intros k D m d r E. assert (K:7<=k) by lia.
 set (x:=horizonX k). set (y:=horizonY k). set (u:=fourthAge k).
 pose proof (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as X. pose proof (computed_third k (PeanoNat.Nat.lt_le_incl _ _ K)) as Y. fold x y in X,Y.
 pose proof (proj2 (third_room k a x y E X Y)) as T.
 change (visits_left (S a)<=thirdLength y) in T.
 pose proof (proj1 (initial_rules k a 5 E)) as V.
 pose proof (pin_fourth n a E) as H.
 pose proof (left_enough (S a)) as L.
 pose proof (provision_bounds k 0 _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (proj1 (fourth_facts k a E)) (proj1 V)) as G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength y)) as P.
 change (priceStop (profile k 0) (amount k 0) (thirdLength y) u) in P.
 pose proof (proj1 (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) T G V (proj1 H) P)) as B.
 destruct (frame_due k a x y u E X Y ltac:(lia) P) as [Clock Paid].
 pose proof (narrow n _ 2 (visitDate (prefix2 k)) (profile k 0) (amount k 0) _ _ 5 u (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl eq_refl
   (before_shift (prefix2 k) ltac:(change (2<=3);lia)) H V P ltac:(lia) (proj1 G)) as W.
 split.
 - change (visits_left a<=thirdLength u). rewrite <-(shrink_left a) at 1.
   unfold thirdLength. apply Nat.Div0.div_le_mono;lia.
 - split;[exact (age_window k a x m E X Clock)|]. split.
   + refine (caller_limit n (prefix2 k) (profile k 0) (amount k 0) u d r x (PeanoNat.Nat.lt_le_incl _ _ K) X ltac:(lia) _ Paid (proj1 W) _).
     * change (thirdDate (thirdDate u)<=x).
       pose proof (proj1 P) as U. pose proof (proj1 (proj2 Y)).
       pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))).
       pose proof (third_tail x ltac:(lia)) as R.
       assert (I0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);change (u<=(y-9)/4) in U;lia).
       pose proof (third_tail y I0). unfold thirdDate in *. lia.
     * intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))).
   + refine (pin_caller n (fourthSite k) (prefix2 k) _ _ u d r ltac:(lia) (proj1 W) (proj2 W) _).
     intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))).
Qed.
End lin3e654_frame.

Module lin3e764_base.
Import lin3e221_loop lin3e584_row lin3e584_plan lin3e636_base lin3e642_pay lin3e565_tail lin3e650_root lin3e651_due lin3e653_find lin3e653_start
 lin3e763_chain lin3e654_frame lin3e764_clock lin3e764_keep lin3e653_site lin3e617_path.
Local Opaque profile amount horizonX horizonY limitAt lin3e550_first.firstPrice lin3e570_row.rowFund lin3e644_row.rowFacts lin3e583_block.routePaid
 lin3e38_lvl.PL lin3e39_inst.lamT lin3e632_row.exactRow lin3e647_price.priceStop.
Lemma fourth_date k z : dateZ z (fourthSite k)=date (fourthSite k).
Proof.
 unfold dateZ,date,stampZ,stamp. f_equal. f_equal.
 unfold fourthSite,lowerSite,update.
 repeat match goal with |- context [if ?b then _ else _] => destruct b end;reflexivity.
Qed.
Definition carried n z i a m s :=
 let k:=level n in let D:=windowRows k i in let d:=profile k (S i) in let r:=amount k (S i) in
 visits_left a<=m /\ clockAt D m<=horizonX k /\ due D m /\
 trackedZ z n s (length D) (visitDate D) d r m (callerState n D d r).
Lemma base_carry n z a :
 let k:=level n in k=a+7 ->
 carried n z 0 a (thirdLength (fourthAge k)) (fourthSite k).
Proof.
 intros k E. assert (K:7<=k) by lia.
 destruct (pin_frame n a E) as (L & U & C & B).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength (horizonY k))) as V.
 fold k in L. assert (M:9<=fourthAge k).
 { pose proof (left_enough a). unfold thirdLength in L.
   pose proof (Nat.Div0.mul_div_le (fourthAge k-9) 4). lia. }
 destruct (frame_due k a _ _ _ E (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) (computed_third k (PeanoNat.Nat.lt_le_incl _ _ K)) M V) as [X T].
 split;[exact L|]. split;[exact X|]. split;[exact T|]. split;[exact C|].
 intros R w c H P. destruct (B R w c H P) as (dst & Path & Pin).
 exists dst. split;[exact Path|].
 unfold pinnedZ. fold k. rewrite fourth_date. exact Pin.
Qed.
End lin3e764_base.

Module lin3e764_frame.
Import lin3e221_loop lin3e41_tow lin3e584_row lin3e584_plan lin3e570_row lin3e38_lvl lin3e642_pay lin3e565_seed lin3e644_transfer lin3e647_price
 lin3e648_rules lin3e641_seed lin3e565_tail lin3e39_inst lin3e650_last lin3e651_due lin3e653_find lin3e653_start lin3e684_depth lin3e763_chain
 lin3e763_facts lin3e764_clock lin3e764_keep lin3e653_site lin3e617_path lin3e619_join lin3e764_base.
Local Opaque amount horizonX horizonY limitAt lin3e550_first.firstPrice rowFund lin3e583_block.routePaid PL lamT lin3e632_row.exactRow present
 lin3e647_cut.capped.
Lemma add_caller n z i a m s :
 let k:=level n in let d:=profile k (S i) in let r:=amount k (S i) in
 let u:=limitAt d r m in
 k=S i+a+7 -> S i<=z -> carried n z i (S a) m s ->
 carried n z (S i) a (thirdLength u) (update s (4+i) d r m u).
Proof.
 intros k d r u E I0 (L & H & U & V).
 set (D:=windowRows k i). fold k D d r in H,U,V.
 assert (K:7<=k) by lia.
 pose proof (generated_facts k (S i) (S a) ltac:(lia) ltac:(lia)) as F.
 pose proof (profile_rules k (S i) _ _ _ 5 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) F ltac:(lia)) as Rules.
 pose proof (provision_bounds k _ _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (proj1 F) (proj1 Rules)) as G.
 fold d r in Rules,G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec d r m) as P. fold u in P.
 pose proof (left_enough (S a)) as T.
 pose proof (proj1 (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) L G Rules (proj1 V) P)) as B.
 assert (Len:length D=3+i) by exact (window_length k i).
 assert (A:dP d=PL (level n) (S (S (length D)))) by
   (rewrite Len;unfold d;rewrite price_at;replace (4+S i) with (S (S (3+i))) by lia;reflexivity).
 assert (J:dlam d=lamT (S (length D))).
 { rewrite Len. unfold d. replace (S (3+i)) with (S (rowIndex (S i))) by (unfold rowIndex;lia). reflexivity. }
 pose proof (narrowZ z n s _ _ _ _ _ _ 5 u (PeanoNat.Nat.lt_le_incl _ _ K) A J (time_raw z D ltac:(lia)) V Rules P ltac:(lia) (proj1 G)) as W.
 replace (S (length D)) with (4+i) in W by lia.
 set (j:=thirdLength u).
 pose proof (third_tail u ltac:(lia)) as Tail. fold j in Tail.
 assert (C:clockAt D u<=horizonX k) by
    exact (Nat.le_trans _ _ _ (lin3e619_join.earlier_clock D u m (proj1 P)) H).
 assert (Paid:due (D++[(d,r)]) j).
 { apply due_tail.
   - exact (lin3e619_join.paid_prefix D (thirdDate j) m ltac:(pose proof (proj1 P);lia) U).
   - intros l Y. apply (price_due d r u Rules (proj2 (proj2 P))). unfold thirdDate in *. lia. }
 assert (Pay:forall l,thirdDate j<=l<u -> rowFund d r l).
 { intros l Y. exact (proj1 (proj2 (proj2 Rules)) _ (proj2 (proj2 P) l (proj2 Y))). }
 assert (Eq:windowRows k (S i)=D++[(d,r)]) by reflexivity.
 unfold carried. fold k. rewrite Eq.
 split.
 - rewrite <-(shrink_left a) at 1. unfold j,thirdLength. apply Nat.Div0.div_le_mono;lia.
 - split.
   + rewrite time_tail. exact (Nat.le_trans _ _ _ (lin3e619_join.earlier_clock D _ u (proj1 Tail)) C).
   + split;[exact Paid|]. split.
     * exact (caller_limit n D d r u _ _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) ltac:(lia) C Paid (proj1 W) Pay).
     * exact (pin_callerZ z n _ D d r u _ _ ltac:(lia) (proj1 W) (proj2 W) Pay).
Qed.
Theorem carry_frame n z i a :
 let k:=level n in k=i+a+7 -> i<=z ->
 let '(m,s):=ordinary k i in carried n z i a m s.
Proof.
 induction i as [|i IH] in a |- *;intros k E J.
 - exact (base_carry n z a E).
 - pose proof (IH (S a) ltac:(fold k;lia) ltac:(lia)) as B.
   fold k in B. cbn [ordinary]. destruct (ordinary k i) as [m s].
   exact (add_caller n z i a m s E J B).
Qed.
End lin3e764_frame.

Module lin3e764_upper.
Import lin3e550_first lin3e626_clock lin3e635_stream lin3e637_depth lin3e639_limit lin3e617_path.
Lemma scale_clock ds z j :
 length ds=S (S (S z)) ->
 (Z.of_nat (clockAt ds j)+3=64*4^Z.of_nat z*(Z.of_nat j+3))%Z.
Proof.
 intro L. pose proof (f_equal Z.of_nat (caller_clock ds j)) as H.
 rewrite L,!Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add in H.
 change (Z.of_nat 4) with 4%Z in H. change (Z.of_nat 3) with 3%Z in H.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in H by lia. nia.
Qed.
Lemma window_upper k z a D x m :
 k=z+a+7 -> length D=S (S (S z)) -> firstPrice k x -> clockAt D m<=x ->
 match a with 0=>m<11 | S b=>m<parent_age 3 (horizon b 11) end.
Proof.
 intros K L X C.
 assert (E:(4^Z.of_nat k=4^Z.of_nat z*4^Z.of_nat a*16384)%Z).
 { rewrite K,!Nat2Z.inj_add,!Z.pow_add_r by lia. reflexivity. }
 assert (P:(1<=4^Z.of_nat z)%Z) by (apply (Z.pow_le_mono_r 4 0);lia).
 pose proof (scale_clock D z m L) as B.
 assert (U:(Z.of_nat (clockAt D m)+3<864*4^Z.of_nat z*4^Z.of_nat a)%Z).
 { apply Z.nle_gt. intro H.
   exact (Nat.lt_irrefl x (Nat.lt_le_trans _ _ _ (refuse_age k x (clockAt D m)
     ltac:(lia) X ltac:(nia)) C)). }
 destruct a as [|b].
 - change (4^Z.of_nat 0)%Z with 1%Z in U. nia.
 - pose proof (f_equal Z.of_nat (horizon_exact b 11)) as T.
   rewrite !Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add in T.
   change (Z.of_nat 4) with 4%Z in T. change (Z.of_nat 11) with 11%Z in T.
   change (Z.of_nat 3) with 3%Z in T.
   assert (R:(1<=4^Z.of_nat b)%Z) by (apply (Z.pow_le_mono_r 4 0);lia).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in U by lia.
   unfold parent_age. nia.
Qed.
End lin3e764_upper.

Module lin3xu8_pass.
(* The entry passes row four and the rows above it, each of them quiet or spent (unpaid at a date 2 mod 4). pass_core is the pass of one row: a quiet row
   by lin3e766_view.retry_row, a spent row by lin3xu8_visit.spent_visit with the numbers of lin3xu8_good and lin3xu8_visit.spent_room. descent is the
   induction: rows 2 .. z+2 with any mix of quiet and spent states -> the entry reaches row three with the runs rowsRuns (rowsV k 2 false us) R. *)
Import Individual62 lin3e221_loop lin3r_rules lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e642_pay
 lin3e642_call lin3e565_seed lin3e644_transfer lin3e647_price lin3e641_seed lin3e565_tail lin3e650_root lin3e573_guard lin3e601_four lin3e641_early
 lin3e650_pair lin3e648_initial lin3e648_rules lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e763_chain
 lin3e763_facts lin3e764_frame lin3e764_clock lin3e653_site lin3e617_path lin3e729_row lin3e766_view lin3e766_roll lin3e765_back lin3e766_base
 lin3e767_four.
Local Notation isCarry := lin3xu0_state.isCarry.
Local Notation ud := lin3xe2_rows.ud.
Local Notation md := lin3xe2_rows.md.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow.
Lemma due_last D d r j : due (D++[(d,r)]) j -> forall l,l<=j -> lin3e583_block.routePaid d r l.
Proof.
 induction D as [|[v w] D IH];intro H.
 - exact (proj1 H).
 - exact (IH (proj2 H)).
Qed.
Section Core.
Variables (n i:nat).
Let k := level n.
Hypothesis K : 6<=k.
Hypothesis Ik : i+7<=k.
Let d := profile k i.
Let r := amount k i.
Theorem pass_core D R c y st u m :
 md k i=m -> ud k i=u ->
 walkingVisits (dP d) (rowIn d r) m (callerState n D d r) ->
 priceStop d r m u -> readyRow d r (3+i) u m -> 9<=u ->
 (forall l,l<=thirdLength u -> lin3e583_block.routePaid d r l) ->
 (forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l) ->
 isCarry st=false -> Fact k (S (S i)) st ->
 callerState n D d r R u y c -> returnedRow d r u y [] ->
 exists dst,c -[tm]->* dst /\ callerState n D d r (rowsRuns [rowV k (S (S i)) false st] R) m [] dst.
Proof.
 intros Em Eu Walk Stop Ready U9 Route Fund Nc F Start Out.
 assert (Q:lin3xu0_arrive.quiet st=true \/ st=lin3xu0_state.Spent) by (destruct st;auto;discriminate Nc).
 destruct Q as [Q | Sp];[|subst st].
 - destruct (lin3xu0_arrive.up_same k i st Q F) as (E & O). rewrite Em,Eu in O.
   destruct (retry_row _ d r (3+i) u m R y c [] (clock_flexible _ _ _ _) Walk U9 Stop Ready (lin3xe2_rows.one_test _ _ _ _ _ _ O) Start Out) as (dst & Run & At).
   change (runsZ (Pnx (dP d)) [] R) with R in At. rewrite (lin3xe2_rows.one_runs d r u m (3+i) R O) in At.
   exists dst. split;[exact Run|]. rewrite E. unfold lin3xe2_rows.rowP. rewrite Em,Eu. exact At.
 - cbn [Fact] in F. cbv zeta in F.
   change (lin3xu0_row.rD k (S (S i))) with d in F. change (lin3xu0_row.rR k (S (S i))) with r in F.
   rewrite (lin3xu0_row.up_date k i),(lin3xu0_row.up_dead k i),Em,Eu in F.
   destruct F as ((Ev & Lt1 & X12 & Ap & Tl & Toll & W1 & W2) & M4 & Ch).
   pose proof (proj1 (lin3e786_test.phase_two u ltac:(lia)) M4) as Ph.
   assert (Lt:u<m) by lia.
   destruct (lin3e772_test.limit_mark d r (3+i) u m Ready Stop Lt) as (Pos & Dig).
   assert (Over:(dM d<rowPrice d r u)%Z) by (destruct Stop as (_ & [E|E] & _);[(clear - E Lt1 d r;lia)|exact E]).
   destruct (lin3e648_wide.profiles k i K ltac:(lia)) as (Dv & Rg & _).
   destruct (lin3e645_wide.all_width k i K ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
   assert (TP:lin3e774_inside.trainPrice d (rowPrice d r u)).
   { split;[exact Pos|]. split;[exact Ch|].
     intro Mi. exact (lin3xu8_good.profile_good k i (rowPrice d r u) ltac:(clear - K k;lia) ltac:(clear - W3 k;lia) ltac:(clear - W4 k;lia) Dig Mi). }
   assert (V0:(0<=rowPrice d r (thirdDate (thirdLength u)))%Z).
   { refine (proj1 (lin3e570_block.price_bounds d r _ (Fund _ _))). unfold thirdDate in *. clear - Ph d r;lia. }
   pose proof (lin3xu8_visit.spent_room d r u Rg (Route _ (le_n _)) V0 (proj2 (lin3e774_inside.train_limits d _ (proj1 Rg) TP))) as Room.
   destruct (lin3xu8_visit.spent_visit _ d r (3+i) u m R y c (clock_flexible _ _ _ _) Walk Lt Ph Ready (conj Over Tl) TP Room Start Out) as (dst & Run & At).
   exists dst. split;[exact Run|]. unfold rowV,lin3xu0_state.lim. cbv zeta. rewrite (lin3xu0_row.up_date k i),(lin3xu0_row.up_dead k i),Em,Eu.
   cbn [lin3f27_fold.rowsRuns]. exact At.
Qed.
End Core.
(* Row four. *)
End lin3xu8_pass.

Module lin3xu8_entry.
(* what the entry leaves above row two.  Level a variable (k = z+7).
   ten_state : the state of row z at date 10 that lin3f49_tail.history_v gives, as a caller state.   Pass tl : the rows tl bring it to row two's turn. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e20_zone lin3e41_tow.
Local Notation profile := lin3e584_row.profile.
Local Notation windowRows := lin3e763_chain.windowRows.
Section Entry.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate
 lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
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
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate
 lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Definition Pass (tl:list lin3f27_fold.rowD) : Prop := forall R c,
 lin3e650_root.callerState n (windowRows k z) (profile k (S z)) (lin3e584_plan.amount k (S z)) R (lin3e765_back.indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (rowsRuns tl R) dst.

End Entry.
End lin3xu8_entry.

Module lin3ya6_parts.
(* Root and rows of a pinch or fold level as independent arguments. The meeting point is lin3xi2_seed.atRootB n B c: the machine has arrived at the root
   with any bottom B.
   RootLawB R : for every bottom B, from atRootB n B c the machine reaches the stop site with the rear rearG R B: a statement about the root alone. The
   missing root at an even date (lin3ya6_even) and the occupied root at C = 1 mod 4 (lin3ya6_one) are RootLawB.
   RootLawAgain R : the same for the occupied root at C = 3 mod 4, which walks through row two once more (lin3ya6_three.again). *)
Import Individual62 lin3r_rules lin3e221_loop lin3e699_guard lin3e41_tow.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rearG := lin3xt2_prod.rearG.
Section Parts.
Variable (n0:nat).
(* The root part, alone. *)
Local Notation n := (S n0).
Local Notation k := (level n).
Definition RootLawB (R:lin3xt2_prod.rootG) : Prop :=
 forall B c,lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ siteR n (rearG n0 R B) dst.

(* The old arrival is a bare one with the bottom of an ordinary row two. *)
Lemma root_bare U c : lin3e786_fields.atRoot n U c -> lin3xi2_seed.atRootB n (lin3e786_switch.secondOut k (rootDate k) U) c.
Proof. intros (A & B & _). exact (conj A (conj B Logic.I)). Qed.

(* The missing root at an even date, any rows. *)
Theorem even_B : 6<=k -> rootDate k mod 2=0 -> lin3xt2_root.missE k -> RootLawB (lin3xt2_even.evenR k).
Proof. intros K Ev Pr B c At. exact (lin3ya6_even.even_law n B c K Ev Pr At). Qed.
(* The occupied root at C = 1 mod 4 (lin3w43_root.highPrice: the low band lin3x05_case.lowBand and the high band), any rows *)
Lemma occ_rear B : rootDate k mod 2=1 ->
 rearG n0 (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.F1)) B=lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B).
Proof.
 intro O. unfold rearG,lin3xt2_prod.ofOld,lin3xs4_roots.occR,lin3xt2_site.leanRearR,lin3ya6_one.occBot. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv].
 rewrite (lin3x05_slot.mark_odd _ O). unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv].
 destruct (lin3e720_land.slots k (S (rootDate k))) as [[[m G] a] b]. reflexivity.
Qed.
Theorem occ_one_B : 6<=k -> rootDate k mod 4=1 -> lin3w43_root.highPrice k (rootDate k) ->
 RootLawB (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.F1)).
Proof.
 intros K M P B c At. rewrite occ_rear by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 exact (lin3ya6_one.occ_law n B c K M P At).
Qed.
(* The occupied root at C = 3 mod 4: its turn walks once more through row two (lin3ya6_three.again).  The rows part then says where that walk ends. *)
Definition RootLawAgain (R:lin3xt2_prod.rootG) : Prop :=
 forall B B1 c,lin3ya6_three.again k B B1 -> lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ siteR n (rearG n0 R B1) dst.
(* contact up to the edge 15 A <= 352 X, A = 12P+16+4 contact *)
Theorem occ_edge_B : 6<=k -> rootDate k mod 4=3 -> lin3x05_three.mergePrice k (rootDate k) -> (15*(12*Z.of_nat (lin3e223_place.upperP k)+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 RootLawAgain (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)).
Proof.
 intros K M P X B B1 c Ag At.
 assert (O:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 replace (rearG n0 (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)) B1) with (lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B1)).
 - exact (lin3ya6_three.three_edge_law n B B1 c K M P X Ag At).
 - unfold rearG,lin3xt2_prod.ofOld,lin3xs4_roots.occR,lin3xt2_site.leanRearR,lin3ya6_one.occBot. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv].
   rewrite (lin3x05_slot.mark_odd _ O). unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv].
   destruct (lin3e720_land.slots k (S (rootDate k))) as [[[m G] a] b]. reflexivity.
Qed.
(* The same root, contact up to 23/4 X. *)
Theorem occ_three23_B : 6<=k -> rootDate k mod 4=3 -> lin3x05_three.mergePrice k (rootDate k) ->
 (let x:=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k)) in
  1024*4^Z.of_nat (lin3e223_place.upperP k)*x+256*4^Z.of_nat (lin3e223_place.upperP k)+8<=5888*(4^Z.of_nat (lin3e223_place.upperP k)*4^Z.of_nat (lin3e223_place.upperP k)))%Z ->
 RootLawAgain (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)).
Proof. intros K M P X. exact (occ_edge_B K M P (lin3ya6_three.edge_23 k _ K X)). Qed.

End Parts.
End lin3ya6_parts.

Module lin3xv6_cover.
(* Integer descriptions of the kinds of row used by the cover theorems. paid k j: the price of row j at its date reaches the toll. topDates k: the
   residues mod 4 of the last three dates, and which of these rows are tied or paid; lin3xw3_top.top_of proves it. *)
Import lin3e221_loop lin3e41_tow lin3e20_zone lin3e9_unit lin3e573_order lin3xu0_state lin3xv6_kind lin3xv6_link.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e227_upper.tollL AP valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields
 lin3e653_start.horizonX lin3e653_start.horizonY.
Definition paid (k j:nat) : Prop := rU k j<>rM k j /\ (rowToll k j<=price k j)%Z.
(* What a cover needs of the top three dates. lin3xw3_top.top_of proves it from the prices of the top rows. *)
Definition topDates (k:nat) : Prop := rU k (k-7) mod 4=2 /\ rU k (k-6) mod 4=3 /\ rU k (k-5) mod 4=1 /\ (rU k (k-7)=rM k (k-7) \/ paid k (k-7)) /\ rU k (k-5)=rM k (k-5).
(* The kinds in integers. *)

Lemma kind_paid k j : kindOf k j=Paid <-> paid k j.
Proof.
 unfold kindOf,paid. destruct (Nat.eqb_spec (rU k j) (rM k j)) as [E|N];[split;[discriminate|intros (A & _);contradiction]|].
 destruct (Z.leb_spec (rowToll k j) (price k j)) as [T|T];[split;[intros _;split;assumption|reflexivity]|].
 split;[destruct (Nat.odd (rU k j));[discriminate|destruct (_=?_);discriminate]|lia].
Qed.
Lemma kind_dec (a b:rstate) : a=b \/ a<>b. Proof. destruct a,b;(left;reflexivity) || (right;discriminate). Qed.
Lemma tie_kind k j : kindOf k j=Tie <-> rU k j=rM k j.
Proof.
 unfold kindOf. destruct (Nat.eqb_spec (rU k j) (rM k j)) as [E|N];[split;[intros _;exact E|reflexivity]|]. split;[|contradiction].
 destruct (_<=?_)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_=?_);discriminate.
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
(* From z >= 1 to z >= 2: level 8 is a child level, so the top row has room for one raised deadline. *)
Lemma z2 : 1<=z -> 2<=z. Proof. intro Zp. destruct (Nat.eq_dec z 1) as [E|E];[|clear - Zp E;lia]. exfalso. rewrite Kz,E in Rg. destruct Rg;discriminate. Qed.
Lemma c24 : 24<=C. Proof. pose proof (lin3x05_shape.root_big n z Kz) as B. clear - B. lia. Qed.

End Cover.
End lin3xv6_cover.

Module lin3ya6_again.
(* One more walk through any row two, at the date S finalCall C.
   After its short first turn row two is a counter from the date S x (x = horizonX k) with the first marker x/2 over some runs B, and
   lin3e771_walk.next_pass is its next ordinary turn, whatever B is.
   low_again : that turn, for every B (for the odd row, the spent slot at 2 mod 4 and the bare gap at 0 mod 4 alike); any_again : lin3ya6_three.again
   from secondOut k C U to secondOut k (S C) U, row two paid or not. *)
Import Individual62 lin3e41_tow lin3e227_upper lin3e437_six lin3e554_source lin3e570_row lin3e653_start lin3e659_bound lin3e664_prefix lin3e668_law
 lin3e671_law lin3e672_lean lin3e695_edge lin3e716_iter lin3e729_caller lin3e766_growth lin3e766_roll lin3e766_view lin3e786_ready lin3e786_switch.
Local Opaque wideMarker lin3e573_order.valueAt tollL horizonX finalCall rearAfter initialUpper rowPrice rowIn secondD lin3e594_prefix.passGaps.
Theorem low_again k C B :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalCall C in
 6<=k -> lin3e548_cut.firstOver k C -> (rowPrice d r x<tollL (dP d))%Z ->
 walks (dP d) (rowIn d r (S m)) [] (afterPasses d r (S x) (x/2) (S m) B) [] (afterPasses d r (S x) (x/2) (S (S m)) B).
Proof.
 intros d r x m K F Cheap.
 pose proof (proj1 (final_bounds k C K F)) as J. fold x m in J.
 destruct (second_ready k x m K (computed_second k K) J) as [(_ & Loss & _) Ready].
 destruct (Ready ltac:(lia)) as (V & L & Rap & Long & Line & Dig).
 apply (lin3e771_walk.next_pass d r (S x) (x/2) (S m) B V Rap Line ltac:(lia)).
 - destruct (lin3e664_prefix.usable d r x V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r x) (x/2)) as [A|A].
   + exfalso. exact (proj1 (Z.lt_nge _ _) Cheap (proj1 (first_iff d r x V Rap) (or_introl A))).
   + replace (x/2) with (wideMarker d r x) by lia. exact Good.
 - apply (restart_visits d r 1 x V L Rap Long Dig). change (dM d<rowPrice d r x)%Z. destruct Loss as [E|A];[exfalso;clear - E J;lia|exact A].
Qed.
Theorem any_again k U : 6<=k -> rootDate k mod 4=3 -> 12<=rootDate k ->
 lin3ya6_three.again k (secondOut k (rootDate k) U) (secondOut k (S (rootDate k)) U).
Proof.
 intros K M L. destruct (secondToll k) eqn:Tl;[exact (lin3ya6_three.paid_again k U K M Tl)|].
 pose proof (root_date k K) as F.
 assert (Cheap:(rowPrice (secondD k) (initialUpper k) (horizonX k)<tollL (dP (secondD k)))%Z) by (unfold secondToll in Tl;cbv zeta in Tl;apply Z.leb_gt;exact Tl).
 pose proof (proj1 (final_bounds k (rootDate k) K F)) as J.
 unfold lin3ya6_three.again. cbv zeta. unfold secondOut. rewrite Tl. rewrite (lin3x05_slot.final_next _ L M).
 destruct (horizonX k mod 2=?1).
 - unfold retryRow,returnedRuns.
   rewrite (proj2 (Nat.ltb_lt (horizonX k) (S (finalCall (rootDate k)))) ltac:(lia)),(proj2 (Nat.ltb_lt (horizonX k) (S (S (finalCall (rootDate k))))) ltac:(lia)),(proj2 (Z.ltb_lt _ _) Cheap). cbn [andb].
   destruct (returnFields _ _ _) as [[[j G] a] b]. eexists. eexists.
   split;[exact (low_again k (rootDate k) _ K F Cheap)|reflexivity].
 - unfold lin3e767_resume.afterPaid. cbv zeta. eexists. eexists. split;[exact (low_again k (rootDate k) _ K F Cheap)|reflexivity].
Qed.
End lin3ya6_again.

Module lin3ya6_rows.
(* Row two walked once more by the occupied root at C = 3 mod 4.
   row_again : one more turn of a row two in an even state, whatever its slot. raised_law : row two at the later root date S C, paid or unpaid (odd,
   spent): SecondLaw n0 (S C). *)
(* a row two of the shape of the even states (one slot, first date S x, x even): one more turn, whatever the slot *)
Import Individual62 lin3r_rules lin3e221_loop lin3e41_tow lin3e227_upper lin3e437_six lin3e554_source lin3e570_row lin3e653_start lin3e668_law
 lin3e671_law lin3f27_link.
Local Notation Carry := lin3xu0_state.Carry.
Local Notation Tie := lin3xu0_state.Tie.
Local Notation Paid := lin3xu0_state.Paid.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt tollL horizonX finalCall lin3e716_iter.rearAfter initialUpper rowPrice rowIn secondD
 lin3e594_prefix.passGaps rootDate lin3e786_switch.secondToll.
Theorem row_again k F T : let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalCall (rootDate k) in
 6<=k -> x mod 2=0 -> (rowPrice d r x<tollL (dP d))%Z -> lin3ya6_three.again k (rowRuns d r (S x) (S m) F T) (rowRuns d r (S x) (S (S m)) F T).
Proof.
 intros d r x m K Ev Ch. unfold lin3ya6_three.again,rowRuns. cbv zeta. rewrite (lin3f34_rows.half_even x Ev).
 eexists. eexists. split;[exact (lin3ya6_again.low_again k (rootDate k) _ K (root_date k K) Ch)|reflexivity].
Qed.
Section Rows.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypotheses (Kz:k=z+7) (Z1:0<=z).
Lemma r7 : 6<=k. Proof. clear - Kz. lia. Qed.
Lemma r12 : 12<=C. Proof. exact (lin3x05_one.root_large k r7). Qed.
(* row two at the later root date *)
Theorem raised_law s2 : C mod 4=3 -> s2<>Tie -> s2<>Carry -> Fact k 0 s2 -> SecondLaw n0 (S C) (rowV k 0 true s2).
Proof.
 intros M N1 N2 F. pose proof r7 as K. pose proof (lin3x05_slot.final_next C r12 M) as Fn.
 destruct s2;try (exfalso;exact (N1 eq_refl));try (exfalso;exact (N2 eq_refl)).
 1:exact (lin3xu0_arr.head_occ n0 z Kz Z1 Paid r12 M eq_refl F).
 1:exact (lin3xu0_arr.head_occ n0 z Kz Z1 lin3xu0_state.Tall r12 M eq_refl F).
 - destruct (lin3xu0_arr.head_law n0 z Kz Z1 _ N1 N2 F) as (Ok & _). split;[exact Ok|].
   cbn [Fact] in F. cbv zeta in F. destruct F as (_ & O). change (lin3xe2_row.oddRow (secondD k) (initialUpper k) (horizonX k) (S (finalCall C))) in O. destruct O as (Od & J & Cap & Tl & _ & W & _).
   intro U. assert (Hf:S (horizonX k)/2=S (horizonX k/2)) by (pose proof (Nat.div_mod_eq (horizonX k) 2);pose proof (Nat.div_mod_eq (S (horizonX k)) 2);pose proof (Nat.mod_upper_bound (S (horizonX k)) 2 ltac:(lia));lia).
   pose proof (lin3v18_second.second_low_odd k (S C) U (lin3xu0_arr.toll_cheap n0 Tl) Od ltac:(rewrite Fn;lia) Cap (fun _=>or_introl (eq_ind _ (fun a=>_<=a) W _ Hf))) as E.
   rewrite E,Fn. reflexivity.
 - destruct (lin3xu0_arr.head_law n0 z Kz Z1 _ N1 N2 F) as (Ok & _). split;[exact Ok|].
   cbn [Fact] in F. cbv zeta in F. destruct F as (O & _). change (lin3xu0_walk.evenRow (secondD k) (initialUpper k) (horizonX k) (S (finalCall C))) in O. destruct O as (Ev & _ & _ & _ & Tl & _).
   intro U. rewrite (lin3v18_second.second_low_even k (S C) U (lin3xu0_arr.toll_cheap n0 Tl) Ev),Fn. reflexivity.
Qed.
End Rows.
End lin3ya6_rows.
