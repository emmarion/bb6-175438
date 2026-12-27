(* 29 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb d0_to_e12_ret d27_to_e65_tail d31_to_e16_pi d40_to_r20_jumpc e103_to_xv8_ftr e110_to_h08_path
 e111_to_e612_bound e115_to_e362_gate e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e185_to_e650_third e213_to_e220_choice e213_to_e221_partial
 e221_to_e613_wide e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e549_four e22_to_e55_even e232_to_e493_land
 e239_to_e506_start e246_to_h10_exit e246_to_h81_walk e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge
 e27_to_xv8_fall e308_factor_to_test e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e33_to_e115_p10 e343_to_e695_law
 e36_to_e78_old e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e544_to_h24_row e547_to_h17_limit e565_to_exv_law e586_to_e762_edge e629_to_e636_short e630_to_e674_lift e703_balance_to_balance
 e714_to_x04_gap e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e20_den.
Import lin3b2_rle lin3d25_train.
Fixpoint trainRunsN (hs : list N) (Rr : list run) : list run :=
  match hs with [] => Rr | h :: hs' => (S1, 6%N) :: (S0, h) :: trainRunsN hs' Rr end.
Lemma trainRunsN_den hs Rr : den (trainRunsN hs Rr) 0inf = trainR (map N.to_nat hs) (den Rr 0inf).
Proof. induction hs as [|h hs IH]; [reflexivity|]. cbn [trainRunsN den map trainR]. rewrite IH. reflexivity. Qed.
End lin3e20_den.

Module lin3e326_convert.
Import lin3b2_rle lin3e221_loop lin3e221_place lin3e221_full lin3e115_entry lin3e25_stop lin3e35_kap lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s
 lin3e326_tokens lin3e35_cst lin3e37_lean lin3e0_fastphi lin3e213_pair lin3e220_choice.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma frozen_runs ka i t w R :
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf.
Proof.
 unfold frozenM.
 pose proof (WOvR_den (sizeM ka) ((S0,N.of_nat (residueM ka i (2+t) w))::R) 0inf) as E.
 cbn [den] in E. rewrite Nat2N.id in E. eexists. symmetry. exact E.
Qed.
Lemma ample_trail ka m : 3<=ka -> sufficient ka m -> (L6K ka<=N.of_nat (m+3))%N.
Proof.
 intros K [_ H]. unfold fixedCost in H. rewrite (KR_K ka K) in H.
 rewrite LpF_eq. pose proof (LpN_lin (PK ka)). lia.
Qed.
Lemma pair_trail n N k t m l R c nn :
 let ka:=level n in let a:=basePair ka k+2 in
 let i:=i4K ka (basePair ka k) in
 fitsK ka nn -> 4<=a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 PairInv n N k t (Returned m) l (den R 0inf) c ->
 (L6K ka<=N.of_nat (m+3))%N /\
 TrL ka a t (N.of_nat (m+3)) [] R (pending ka N k l) c.
Proof.
 intros ka a i F A B V (_ & _ & T & M & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 split;[exact (ample_trail _ _ K M)|].
 pose proof (proj2 T (t+1) ltac:(lia)) as H.
 pose proof (truncated_walk ka nn a t (N.of_nat (m+3)) R (pending ka N k l) K F A B) as L.
 cbv zeta in L. replace (i0K ka+(a-2)) with i in L by (unfold i,i4K,a;lia).
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in L by lia.
 exact (L V H).
Qed.
End lin3e326_convert.

Module lin3e445_root.
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e30_carry lin3e257_gate lin3e223_cycle lin3e228_free lin3e223_place lin3e227_relay
 lin3e221_loop lin3e259_block lin3e257_measured lin3e36_resK lin3e368_origin lin3e369_relay lin3e374_dates lin3e137_cnt.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition root_budget n irr A Q :=
 let ka:=level n in
 2*pairsB irr A (Q+1)<=cntA (S n) irr /\
 fitsK ka (pairBase ka irr (pairsB irr A Q)+10) /\
 gates ka (indexB irr A (Q+2)) (waitB irr A (Q+2)).
Local Opaque balanceAt.
End lin3e445_root.

Module lin3e669_align.
Import lin3e41_tow lin3e664_prefix lin3e665_align lin3e548_cut lin3e323_land lin3e504_hist lin3e504_class lin3e257_measured lin3e259_index
 lin3e530_ledger lin3e594_prefix lin3e544_head lin3e669_origin lin3e664_solid lin3e653_find lin3e9_unit lin3e15_ucls lin3e573_order lin3e594_pass
 lin3e567_order.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX
 lin3e653_start.horizonY lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e570_row.present lin3e584_row.profile lin3e570_row.rowFund
 lin3e578_head.rootCall lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date.
Definition limitMarker d r u m :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) m.
Definition rootLen k Q :=
 limitMarker (lowD k 3) (lin3e504_hist.due k 0) Q (markerAt 2 Q).
Lemma bottom_land k C Q i :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> lin3e548_cut.firstOver k C -> C<=Q -> i<=markerAt 2 Q ->
 (dlo d<=valueAt d r Q i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r Q i)).
Proof.
 intros d r K F L J B.
 pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le (Q+1) 2).
 unfold markerAt in J. destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 unfold d,r. rewrite bottom_price by lia.
 exact (proj2 (lin3e504_class.marker_class k (S Q) i ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Theorem bottom_long k C u :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> lin3e548_cut.firstOver k C -> C<=u -> durable d r u.
Proof.
 intros d r K F U v i L J B.
 refine (bottom_land k C v i K F ltac:(lia) _ B).
 unfold markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono u (v+1) 2 ltac:(lia))).
Qed.
Lemma floor_value d r C i :
 viable d r -> i<=C -> (dlo d<=valueAt d r C i)%Z.
Proof.
 intros (D & A & B & R) L.
 pose proof (mark_order d r 0 0 C i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
 unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
 exact (Z.le_trans _ _ _ R V).
Qed.
Local Opaque lin3h15_e504_hist.due lowD.
Theorem first_prefix k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=rootLen k C in
 6<=k -> lin3e548_cut.firstOver k C ->
 h<=markerAt 2 C /\ markerAt 2 C<=C /\
 intact d r (S C) h /\ paidSteps d r C h.
Proof.
 intros d r h K F.
 destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) (markerAt 2 C)) as (J & _ & G).
 change (h<=markerAt 2 C) in J.
 assert (U:markerAt 2 C<=C).
 { unfold markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. }
 split;[exact J|]. split;[exact U|].
 destruct (proj1 (bottom_ready k K)) as (D & A & B & R).
 fold d r in D,A,B,R.
 assert (Offer:forall i,i<h -> (dlo d<=valueAt d r C i<=AP (dP d))%Z).
 { intros i I. split;[|apply Z.leb_le,G,I].
   exact (floor_value d r C i (proj1 (bottom_ready k K)) ltac:(lia)). }
 split.
 - unfold intact,solid,saved,ledger,tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   exact (proj2 (proj2 (proj2 (proj2 (bottom_ledger k 3 ltac:(lia))))) _ (Offer i ltac:(lia))).
 - intros i I. split.
   + exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Offer i I))).
   + exact (bottom_land k C C i K F (le_n _) ltac:(lia) (Offer i I)).
Qed.
End lin3e669_align.

Module lin3e669_first.
Import lin3e221_loop lin3e223_place lin3e41_tow lin3e666_tail lin3e504_hist lin3e257_measured lin3e227_upper lin3e573_order lin3e669_align
 lin3e556_run lin3e669_entry.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow
 lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e570_row.present lin3e584_row.profile
 lin3e570_row.rowFund lin3e578_head.rootCall lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate
 lin3e502_date.first_date lin3h15_e504_hist.due rootLen lin3e594_prefix.passGaps lin3e661_place.installed.
Lemma root_split n :
 flexible (upperP (level n)) (onRoot n).
Proof.
 intros R j z c T w H E. exact (change_tail _ _ _ _ _ _ _ _ E H).
Qed.
Definition rootPays k C :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 (tollL (dP d)<=valueAt d r C (rootLen k C))%Z.
End lin3e669_first.

Module lin3e671_law.
Import lin3e548_cut lin3e653_find lin3e547_unit lin3e547_product lin3e547_bounds lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength limitAt lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e584_row.profile lin3e570_row.rowFund lin3e578_head.rootCall
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date lin3h15_e504_hist.due
 lin3e594_prefix.passGaps.
Definition rootDate k :=
 boundary_at (fun u=>(increase u * startMass k<=?limitMass k)%Z) (S (P0K k)).
Lemma root_date k :
 6<=k -> lin3e548_cut.firstOver k (rootDate k).
Proof.
 intro K.
 destruct (boundary_spec (fun u=>(increase u * startMass k<=?limitMass k)%Z) (S (P0K k)))
   as (_ & J & H). fold (rootDate k) in J,H. split.
 - intros i I. exact (proj2 (full_limit k i) (proj1 (Z.leb_le _ _) (H i I))).
 - destruct J as [J|J].
   + rewrite J. apply late_date;[lia|lia|unfold slow,pK;lia].
   + apply Z.leb_gt in J. intro L. apply full_limit in L. lia.
Qed.
Local Opaque rootDate.
End lin3e671_law.

Module lin3e696_last.
Import Individual62 lin3e41_tow lin3e573_order lin3e653_find lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e227_upper lin3e9_unit
 lin3e695_law lin3e669_align lin3e669_first.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e659_bound.wideMarker capital lin3e570_row.rowPrice valueAt.
Definition rootFull k C :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 (tollL (dP d)<=valueAt d r C (markerAt 2 C))%Z.
Lemma full_last k C :
 6<=k -> rootFull k C -> rootFirst k C \/
 (rootPays k C /\ rootLen k C=markerAt 2 C).
Proof.
 intros K X.
 set (d:=lowD k 3). set (r:=lin3e504_hist.due k 0).
 set (m:=markerAt 2 C). set (h:=rootLen k C).
 change (tollL (dP d)<=valueAt d r C m)%Z in X.
 destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) m)
   as [J [E _]].
 change (h<=m) in J.
 change (h=m \/ (valueAt d r C h<=?AP (dP d))%Z=false) in E.
 destruct E as [E|E].
 - right. split;[unfold rootPays;fold d r h;rewrite E;exact X|exact E].
 - apply Z.leb_gt in E. destruct (Nat.eq_dec h m) as [A|A].
   + right. split;[unfold rootPays;fold d r h;rewrite A;exact X|exact A].
   + left. destruct (Nat.eq_dec (C mod 2) 0) as [Y|Y].
     * left. assert (B:m=C/2).
       { unfold m,markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)).
         pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
       rewrite B in X. exact X.
     * right. split;[pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia|].
       pose proof (proj1 (bottom_ready k K)) as V.
       pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.Div0.mul_div_le (C+1) 2).
       pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
       pose proof (Nat.Div0.mul_div_le C 2). unfold m,markerAt in J,A.
       exact (Z.lt_le_trans _ _ _ E (mark_order d r C h C (C/2) (proj1 V)
          (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia))).
Qed.
End lin3e696_last.

Module lin3e696_law.
Import Individual62 lin3e695_law lin3e670_initial lin3e696_last.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
Definition rootCase k C := rootFirst k C \/ rootFull k C \/ rootEmpty k C.
End lin3e696_law.

Module lin3e696_room.
Import Individual62 lin3e221_loop lin3e83_law lin3e35_kap lin3e224_margin lin3e221_next lin3e525_relay lin3e548_count lin3e548_cut lin3e547_unit
 lin3e547_bounds lin3e669_origin.
Local Open Scope nat_scope.
Local Opaque P0K lin3e137_cnt.cntA.
Definition lastRoom k := (P0K k-(257+2*k))/36.
Lemma room_exact n Q :
 let k:=level n in 6<=k -> (roomAt n Q <-> Q<=lastRoom k).
Proof.
 intros k K. pose proof (stack_size n) as X. fold k in X.
 pose proof (psize k ltac:(lia)) as H.
 unfold roomAt,margin,smallIndex,lastRoom. fold k.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)).
 unfold pK in *. split;[intros [_ M];lia|intro B;split;lia].
Qed.
Theorem room_past k C :
 6<=k -> lin3e548_cut.firstOver k C -> C+2<=lastRoom k.
Proof.
 intros K F. pose proof (bottom_age k C K F) as B.
 pose proof (psize k ltac:(lia)) as H.
 assert (D:(slow (C-1)+2*Z.of_nat k+162<pK k)%Z).
 { apply Z.lt_nge. intro A. exact (late_date k (C-1) ltac:(lia) ltac:(lia) A (proj1 F (C-1) ltac:(lia))). }
 unfold slow,pK in *. unfold lastRoom.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)). lia.
Qed.
End lin3e696_room.

Module lin3e697_mass.
Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e504_hist lin3e547_product.
Local Open Scope Z_scope.
Local Opaque increase lin3h17_e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
Local Strategy expand [startMass limitMass].
Lemma initial_eq k : startMass k=vL lam2 (kap2K k) (due k 0%nat).
Proof. reflexivity. Qed.
Lemma final_eq k : limitMass k=vL lam2 (kap2K k) (M2K k).
Proof. reflexivity. Qed.
End lin3e697_mass.

Module lin3e697_bridge.
Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e41_tow lin3e223_place lin3e227_upper lin3e259_index lin3e309_factors lin3e504_hist lin3e546_gate
 lin3e547_product lin3e548_cut lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e696_last lin3e697_bound lin3e318_three lin3e696_law.
Local Open Scope Z_scope.
Local Opaque base_power root_power lin3h17_e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K valueAt.
Lemma paid_mass d r C m :
 LvD d -> rapid d -> (m<=C)%nat ->
 capital d (tollL (dP d))<=gainAt (dlam d) C m*capital d r ->
 tollL (dP d)<=valueAt d r C m /\
 ~(gainAt (dlam d) C m*capital d r<=capital d (dM d)).
Proof.
 intros D (G & _ & _ & L & A & _) J. rewrite <-mass_mark by assumption.
 unfold capital,vL. intro T.
 assert (B:tollL (dP d)<=valueAt d r C m) by nia. split;[exact B|nia].
Qed.
Import lin3e41_inv.
Lemma specialize_mass k h c a b t e n j x y z r C :
 let d:=d2T k h c a b t e n j x y z in
 LvD d -> rapid d ->
 vL lam2 a (tollL (upperP k))<=increase C*vL lam2 a r ->
 tollL (dP d)<=valueAt d r C (markerAt 2 C) /\ ~(increase C*vL lam2 a r<=vL lam2 a t).
Proof.
 intros d D R.
 assert (J:(markerAt 2 C<=C)%nat) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 exact (paid_mass d r C _ D R J).
Qed.
Import lin3e697_mass.
Local Opaque startMass limitMass.
Lemma full_after k C :
 (6<=k)%nat -> 2^41*root_power k<=increase C*startMass k ->
 rootFull k C /\ ~ rootLimit k C.
Proof.
 intros K E. destruct (bottom_ready k K) as [V R].
 pose proof (specialize_mass k (k+5) (c2K k) (kap2K k) (lo2K k) (M2K k) false
   (k+5) (D02K k) (k+5) (k+6) 3 (due k 0%nat) C (proj1 V) R) as Q.
 rewrite initial_eq in E.
 specialize (Q (Z.le_trans _ _ _ (full_cost k K) E)). destruct Q as [T U].
 split;[exact T|]. intro P. apply U.
 apply (proj1 (full_limit k C)) in P. rewrite initial_eq,final_eq in P. exact P.
Qed.
Local Opaque rootDate.
Lemma root_squeeze k C :
 (6<=k)%nat -> 0<=increase C -> 0<=increase (S C) ->
 increase C*2^(207+2*Z.of_nat k)<=2^31*base_power k ->
 2^41*base_power k<=increase (S C)*2^(199+2*Z.of_nat k) ->
 rootDate k=S C /\ rootCase k (rootDate k).
Proof.
 intros K A B X Y. destruct (full_after k _ K (root_lower k _ K B Y)) as [T U].
 pose proof (at_cut k _ C ltac:(lia) (root_date k K)) as L.
 pose proof (at_cut k _ (S C) ltac:(lia) (root_date k K)) as H.
 pose proof (proj1 L (root_upper k _ K A X)) as P.
 assert (J:~(S C<rootDate k)%nat) by (intro W;exact (U (proj2 H W))).
 assert (D:rootDate k=S C) by lia.
 split;[exact D|]. rewrite D. right. left. exact T.
Qed.
End lin3e697_bridge.

Module lin3e699_bound.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e547_amount lin3e548_count lin3e653_find lin3e696_room lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque Yq pK P0K lin3e137_cnt.cntA lastRoom lastTurn.
Lemma charge_band k q :
 2^(35*Z.of_nat (q+2))<=charge k q<=2^(36+(2*Z.of_nat k+98)+36*Z.of_nat (q+2)).
Proof.
 destruct (firstY k) as [A B].
 assert (U:1<=Yq k 20 5).
 { refine (Z.le_trans _ _ _ _ A). apply (Z.pow_le_mono_r 2 0);lia. }
 assert (L:2^35<=lam2<=2^36) by (unfold lam2;lia).
 assert (V:0<=lam2^Z.of_nat (q+2)) by (apply Z.pow_nonneg;lia).
 unfold charge. rewrite (Z.pow_add_r 2 (36+_)),(Z.pow_add_r 2 36), (Z.pow_mul_r 2 35), (Z.pow_mul_r 2 36) by lia.
 split.
 - transitivity (lam2^Z.of_nat (q+2));[apply Z.pow_le_mono_l;lia|nia].
 - rewrite <- (Z.mul_assoc (2^36)). apply Z.mul_le_mono_nonneg;try lia.
   + apply Z.mul_le_mono_nonneg;try lia. apply Z.pow_le_mono_l;lia.
Qed.
Local Transparent pK lastRoom.
Lemma charge_early k q :
 (6<=k)%nat -> (q<=lastRoom k)%nat -> turnsOK k q=true.
Proof.
 intros K L. unfold turnsOK. apply Z.ltb_lt.
 refine (Z.le_lt_trans _ _ _ (proj2 (charge_band k q)) _).
 apply Z.pow_lt_mono_r;[lia|unfold pK;lia|].
 pose proof (psize k ltac:(lia)). unfold pK in *. unfold lastRoom in L.
 pose proof (Nat.Div0.mul_div_le (P0K k-(257+2*k)) 36). lia.
Qed.
Lemma charge_late k q :
 turnsOK k q=true -> (35*(q+2)<P0K k)%nat.
Proof.
 unfold turnsOK,pK. rewrite Z.ltb_lt. intro H.
 pose proof (Z.le_lt_trans _ _ _ (proj1 (charge_band k q)) H) as L.
 apply Z.pow_lt_mono_r_iff in L;lia.
Qed.
Local Transparent lastTurn.
Theorem turn_spec k :
 (6<=k)%nat ->
 (lastRoom k<lastTurn k)%nat /\ turnsOK k (lastTurn k)=false /\
 forall q,(q<lastTurn k)%nat -> turnsOK k q=true.
Proof.
 intro K. destruct (boundary_spec (turnsOK k) (P0K k)) as (L & E & B).
 fold (lastTurn k) in *.
 assert (H:turnsOK k (lastTurn k)=false).
 { destruct E as [E|E];[|exact E]. destruct (turnsOK k (lastTurn k)) eqn:A;[|reflexivity].
   pose proof (charge_late k _ A). lia. }
 split;[|exact (conj H B)].
 destruct (le_dec (lastTurn k) (lastRoom k)) as [T|T];[rewrite (charge_early _ _ K T) in H;discriminate|lia].
Qed.
End lin3e699_bound.

Module lin3e699_space.
Import lin3e35_kap lin3e36_resK lin3e83_law lin3e221_loop lin3e259_block lin3e368_origin lin3e374_dates lin3e445_root lin3e502_date lin3e548_count
 lin3e696_room lin3e699_guard lin3e699_bound lin3e36_res.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque Yq pK P0K lin3e137_cnt.cntA lastRoom lastTurn.
Lemma indices q :
 pairsB false 2 q=18+4*q /\ indexB false 2 q=20+8*q /\ waitB false 2 q=3+2*q.
Proof. unfold pairsB,indexB,waitB,indexAt,waitingAt,pairsAt,origin. lia. Qed.
Local Transparent pK lastRoom.
Theorem exact_budget n q :
 let k:=level n in 6<=k -> first_date k<=q ->
 (root_budget n false 2 q <-> turnsOK k q=true).
Proof.
 intros k K L. unfold root_budget. fold k.
 destruct (indices (q+2)) as (_ & E & H).
 rewrite E,H,gates_exact by lia.
 rewrite (proj1 (indices q)),(proj1 (indices (q+1))).
 split;[tauto|]. intro T. pose proof (charge_late k _ T) as B.
 pose proof (stack_size n) as C. fold k in C.
 pose proof (psize k ltac:(lia)) as D. unfold pK in *.
 unfold fitsK,PbK,pairBase,firstIndex,origin,i0K.
 pose proof (Nat.Div0.mul_div_le k 2). split;[lia|split;[split;lia|exact T]].
Qed.
Lemma mature_room k :
 6<=k -> first_date k<=lastRoom k.
Proof.
 intro K. rewrite correct_date.
 pose proof (psize k ltac:(lia)) as D. unfold pK in D.
 unfold lin3e696_room.lastRoom.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)). lia.
Qed.
End lin3e699_space.

Module lin3e699_shift.
Import Individual62 lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e525_bridge lin3e526_path
 lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3e610_mature lin3e445_root
 lin3e699_space.
Local Open Scope nat_scope.
Theorem shift_root n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 first_date ka<=Q -> root_budget n false 2 Q -> gates ka b u -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAt n Fb Rt (S Q) z dst.
Proof.
 intros ka b u L [Count [F B]] A C G V Gap.
 rewrite (proj1 (indices Q)) in F.
 rewrite (proj1 (indices (Q+1))), Nat.add_1_r in Count.
 destruct (indices (Q+2)) as (_ & Ix & It). rewrite Ix,It in B.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
   assert (H:i0K ka+4<=firstIndex false k).
   { apply correct_date in L. unfold firstIndex,origin,k,i0K.
     pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (Id:relayIndex false k i) by (unfold relayIndex,i,firstIndex,k,origin;lia).
   replace (20+8*(Q+2)) with (nextEight b) in B by (unfold nextEight,b,i;lia).
   replace (3+2*(Q+2)) with (twoExtra u) in B by (unfold twoExtra,u,t;lia).
   unfold freeLeft,freeAt. fold ka i t k.
   rewrite (proj2 (Nat.ltb_ge _ _) L),(proj2 (Nat.ltb_ge (S Q) (first_date ka)) ltac:(lia)).
   unfold mature. replace (18+4*S Q) with (fourMore k) in Count |- * by (unfold fourMore,k;lia).
   replace (20+8*S Q) with b by (unfold b,i;lia).
   replace (3+2*S Q) with u by (unfold u,t;lia).
   exact (lift_saved_word n false k _ b u (Lres (S n) Fb) r s m ts Bs _
     H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap).
Qed.
End lin3e699_shift.

Module lin3e699_pin.
Import lin3e27_geo lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay lin3e547_amount lin3e699_guard lin3e699_bound lin3e699_space
 lin3e308_factor lin3e134_tok lin3e221_full lin3e221_blocks lin3e92_inv.
Local Open Scope Z_scope.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom lastTurn.
Definition measured k q := Yq k 20 5*lam2^Z.of_nat (q+2).
Definition fourthBand k q :=
 let x:=1021*256*1021*measured k q in 5*x<2^pK k<=160*x.
Lemma charge_rise k i j :
 (i<j)%nat -> lam2*charge k i<=charge k j.
Proof.
 intro L. unfold charge.
 replace (lam2*(160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (i+2)))) with
  (160*1021*256*1021*(Yq k 20 5*(lam2*lam2^Z.of_nat (i+2)))) by ring.
 apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l.
 - refine (Z.le_trans _ _ _ _ (proj1 (firstY k))). apply Z.pow_nonneg;lia.
 - rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;[unfold lam2;lia|lia].
Qed.
Theorem fourth_date k q :
 (6<=k)%nat -> fourthBand k q -> lastTurn k=q.
Proof.
 intros K H. unfold fourthBand in H. cbv zeta in H.
 assert (F:charge k q=160*(1021*256*1021*measured k q)) by (unfold charge,measured;ring).
 destruct (turn_spec k K) as (_ & X & B). unfold turnsOK in X,B. apply Z.ltb_ge in X.
 destruct (Nat.lt_trichotomy (lastTurn k) q) as [D|[D|D]];[|exact D|].
 - pose proof (charge_rise k _ _ D). unfold lam2 in H0. lia.
 - specialize (B q D). apply Z.ltb_lt in B. lia.
Qed.
Definition fourthFailure k i t :=
 mergeOK k i t /\ mergeOK k (i+2) (S t) /\ enables k (i+4) (S t) /\
 enables k (i+6) (S (S t)) /\ ~mergeOK k (i+6) (S (S t)).
Theorem fourth_break k q :
 (6<=k)%nat -> fourthBand k q ->
 fourthFailure k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K H. pose proof (fourth_date k q K H) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (B & C & D & _).
 assert (U:amount k i t=measured k q) by (apply meter_formula).
 pose proof (V (i+4)%nat (S t) ltac:(lia)) as F.
 pose proof (V (i+6)%nat (S (S t)) ltac:(lia)) as G.
 unfold fourthBand in H. cbv zeta in H. unfold fourthFailure.
 rewrite !merge_amount by (try lia;apply V;lia).
 unfold enables.
 rewrite (cross_Y k ltac:(lia) (i+4) (2+S t) ltac:(lia) (valOKh_exp k ltac:(lia) _ _ F)).
 rewrite (cross_Y k ltac:(lia) (i+6) (2+S (S t)) ltac:(lia) (valOKh_exp k ltac:(lia) _ _ G)).
 fold (amount k (i+4) (S t)) (amount k (i+6) (S (S t))).
 pose proof (valOKh_valOK k ltac:(lia) _ _ F). pose proof (valOKh_valOK k ltac:(lia) _ _ G).
 intuition lia.
Qed.
End lin3e699_pin.

Module lin3e700_space.
Import lin3e35_kap lin3e36_resK lin3e83_law lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e368_origin lin3e502_date lin3e548_count lin3e699_guard
 lin3e36_res lin3e699_bound lin3e699_space.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque Yq P0K cntA lin3e696_room.lastRoom lastTurn.
Definition partialSpace n q :=
 let k:=level n in let h:=18+4*q in
 first_date k<=q /\ 2*fourMore h<=cntA (S n) false /\
 fitsK k (pairBase k false h+10).
Theorem room_to_cross n :
 let k:=level n in 6<=k -> partialSpace n (lastTurn k).
Proof.
 intros k K. destruct (turn_spec k K) as (H & _ & B).
 pose proof (charge_late k _ (B (lastTurn k-1) ltac:(lia))) as L.
 pose proof (stack_size n) as C. fold k in C.
 pose proof (psize k ltac:(lia)) as D. unfold pK in *.
 unfold partialSpace. fold k.
 pose proof (mature_room k K). split;[lia|].
 unfold fourMore,fitsK,PbK,pairBase,firstIndex,origin,i0K.
 pose proof (Nat.Div0.mul_div_le k 2). split;[lia|split;lia].
Qed.
End lin3e700_space.

Module lin3e703_shift.
Import Individual62 lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e526_path lin3e9_inv lin3e9_ret
 lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3b1_jump lin3e222_child lin3e700_space lin3e137_cnt
 lin3e222_pair lin3e223_eight lin3e9_unit lin3e224_class lin3e220_choice lin3e230_enter lin3e540_touch lin3e703_open lin3e703_balance lin3e93_sweep.
Local Open Scope nat_scope.
Definition upperArrival n Fb Q out c :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let j:=i+8 in let d:=S (S t) in
 carryGates ka j d /\
 (0<signedM ka (j+6) (2+S (S d)) (produced ka j d))%Z /\
 exists u x Y,carryData ka j d u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (p4 (upperP ka)<=2*Z.of_N Y)%Z /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=atDate ka Q)%Z /\
 c=upAt (upperP ka) (freeLeft n Fb Q) u x Y out.
End lin3e703_shift.

Module lin3e704_hidden.
Import lin3r_round lin3b2_rle lin3e9_inv lin3e9_ret lin3e221_blocks lin3e20_asc lin3e36_res lin3e36_resK lin3e33_trunc lin3e94_trunc lin3e92_inv
 lin3e92_crossz lin3e83_law lin3e89_climb lin3e108_l1s lin3e103_asc lin3e326_tokens.
Local Open Scope Z_scope.
Theorem hidden_trail ka nn a n Gx R l Bs b Rr :
 (3<=ka)%nat -> fitsK ka nn -> (4<=a<=nn)%nat -> (1<=n)%nat ->
 let i:=(i0K ka+(a-2))%nat in
 valOKh ka i (n+1) -> capK ka<=tokJ ka i (n+1) ->
 ge2 Bs -> (2<=b)%N ->
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den Rr 0inf)=[S0]^^(N.to_nat Gx) *> den R 0inf ->
 TrL ka a n Gx [] R l (Walk (ls l (btoks (blocks ka i n))) Bs b Rr).
Proof.
 intros K F Ha Hn i Hv Hc Ge B E0. rewrite Walk_ls. rewrite closed_blocks by assumption.
 destruct (arr_vals ka nn (a-2) K F ltac:(lia)) as (sf & nf & _ & _ & _ & _ & Et). fold i in Et.
 unfold TrL,TrS,InvS. cbn [runsT runsL]. fold i.
 exists (Z.to_N (tok1 ka i)). split.
 { exists Bs,b,Rr. exact (conj Ge (conj B (conj eq_refl E0))). }
 split;[lia|]. split;[destruct n;[lia|discriminate]|].
 split;[exact (trG_closed ka K i n Hn Hv Hc)|]. split.
 - unfold rzC. destruct n;[lia|]. cbn [seq map hd].
   pose proof (tok_div3 ka K i 2 (le_n 2) ltac:(unfold valOKh,expOK in *;lia)) as E.
   pose proof (R30_tok ka nn K F (a-4) ltac:(lia)) as U.
   replace (i0K ka+(a-4+2))%nat with i in U by (unfold i;lia). rewrite U. lia.
 - pose proof (L30_tok ka nn K F (a-2) ltac:(lia)) as U.
   fold i in U. rewrite U. rewrite Z2N.id by lia. reflexivity.
Qed.
End lin3e704_hidden.

Module lin3e704_size.
Import Individual62 lin3e20_zone lin3e223_place lin3e35_kap lin3e216_room lin3e37_lean lin3e0_fastphi lin3e93_sweep.
Local Open Scope nat_scope.
Lemma big_gap k X :
 (3*p4 (upperP k)<=Z.of_N X)%Z -> (L6K k<=X-2)%N.
Proof.
 intro H. rewrite LpF_eq.
 pose proof (lin3e17_law.LpN_Z (PK k)) as L.
 rewrite <-p4_eq in L.
 pose proof (compare_p4 (S (PK k)) (upperP k) ltac:(unfold upperP,Pnx;lia)).
 lia.
Qed.
End lin3e704_size.

Module lin3e705_gate.
Import lin3e83_law lin3e137_cnt lin3e221_loop lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e502_date lin3e525_relay lin3e548_count
 lin3e699_guard lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin lin3e36_res.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque Yq pK lin3e35_kap.P0K cntA lin3e696_room.lastRoom lastTurn.
Definition tailBase k q := pairBase k false (18+4*q)+10.
Definition tailWait q := S (S (3+2*(q+2))).
Definition tailPairs q := 18+4*S q.
Local Transparent pK.
End lin3e705_gate.

Module lin3e710_exact.
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e223_place lin3e526_path lin3e672_lean lin3e673_left lin3e540_touch lin3e502_date lin3e703_shift
 lin3e700_space lin3e96_ind lin3e221_blocks lin3e368_origin lin3e137_cnt lin3e36_res lin3e92_inv lin3e703_balance lin3e704_size lin3e704_hidden
 lin3e224_balance lin3e108_l1s lin3e705_gate lin3e37_lean lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP.
Definition tokenPrice k q :=
 let x:=remT k (20+8*S q+8) (2+S (S (3+2*S q))) in
 (outputPsi k x+5*outputMass k x)%Z.
Definition externalGap k q := Z.to_N (4+tokenPrice k q/15).
Definition readyWith n Fb q g R dst :=
 let k:=level n in
 TrL k (tailBase k q) (tailWait q) g [] R
 (restAt k false (cntA (S n) false) (tailPairs q) (Lres (S n) Fb)) dst.
End lin3e710_exact.

Module lin3e712_rest.
Import Individual62 lin3r_rules lin3e221_loop lin3e257_measured lin3e504_hist lin3e659_bound lin3e20_zone lin3e91_chain lin3e699_pin lin3e700_space
 lin3e703_shift lin3e223_place lin3e710_exact lin3e594_prefix.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt lin3e696_room.lastRoom
 lin3e699_guard.lastTurn lin3e671_law.rootDate.
Definition previousGaps k q :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in passGaps d r (S q) (wideMarker d r q).
End lin3e712_rest.

Module lin3e717_digits.
Import lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist
 lin3e548_count lin3e549_bounds lin3e573_order lin3e641_early lin3e641_seed lin3e653_start lin3e665_align lin3e668_law lin3e669_origin lin3e671_law.
Local Open Scope Z_scope.
Local Opaque rootDate valueAt lin3e93_sweep.p4 kap2K.
Definition clearanceExp k := (8*k+64)%nat.
Lemma age_growth6 a : (128+8*a<=bound_age (S (S a)))%nat.
Proof.
 induction a as [|a IH];[cbn;lia|].
 change (128+8*S a<=4*bound_age (S (S a))+12)%nat. lia.
Qed.
Lemma room_digits k u j :
 (6<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat ->
 (j+clearanceExp k<=u /\ 2*clearanceExp k<=PbK k /\ clearanceExp k<=upperP k)%nat.
Proof.
 intros K A J.
 destruct (final_bounds k (rootDate k) K (root_date k K)) as [X L].
 pose proof (early_limit6 k (k-6) _ ltac:(lia) (computed_second k K)).
 pose proof (age_growth6 (k-6)).
 pose proof (psize k ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le (u+1) 2).
 unfold clearanceExp,callDate,upperP,Pnx,PbK,pK in *.
 unfold PK. lia.
Qed.
Lemma cash_digits k j a u :
 (6<=k)%nat -> (j+a<=u)%nat -> (2*a<=PbK k)%nat ->
 exists w,valueAt (lowD k 3) (due k 0%nat) u j-c2z k=w*4^Z.of_nat a.
Proof.
 intro K. revert u. induction a as [|a IH];intros u A B.
 - exists (valueAt (lowD k 3) (due k 0%nat) u j-c2z k). cbn [Z.of_nat]. ring.
 - destruct u as [|u];[lia|].
   destruct (IH u ltac:(lia) ltac:(lia)) as [w W].
   pose proof (hres2_J k a ltac:(lia) B) as E.
   apply Z.mod_divide in E;[|pose proof (mZ_pos a);lia].
   destruct E as [v V]. unfold mZ in V.
   rewrite aged_mark by (exact (proj1 (proj1 (bottom_ready k K)))||lia).
   change (exists t,lam2*valueAt (lowD k 3) (due k 0%nat) u j+kap2K k-c2z k=t*4^Z.of_nat (S a)).
   exists (17079353344*w+v).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in V |- * by lia.
   replace ((17079353344*w+v)*(4*4^Z.of_nat a)) with
     (68317413376*(w*4^Z.of_nat a)+v*(4*4^Z.of_nat a)) by ring.
   unfold lam2 in *. lia.
Qed.
Theorem root_digits k u j :
 (6<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat ->
 exists w,valueAt (lowD k 3) (due k 0%nat) u j-c2z k=w*4^Z.of_nat (clearanceExp k).
Proof.
 intros K U J. destruct (room_digits k u j K U J) as (A & B & _).
 exact (cash_digits _ _ _ _ K A B).
Qed.
End lin3e717_digits.

Module lin3e717_space.
Import lin3e20_zone lin3e35_hcr lin3e38_k2 lin3e111_marg lin3e123_tg lin3e223_place lin3e714_train lin3e717_digits.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 kap2K.
Lemma cost_poly k y :
 (6<=k)%nat -> (y<=limit (upperP k))%nat ->
 BQ y<=2^75*(4^Z.of_nat k)^8.
Proof.
 intros K Y. pose proof (P_u k ltac:(lia)) as F.
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (V:Z.of_nat (4*upperP k+16)+1<=256*X) by (unfold upperP,Pnx;lia).
 assert (M:Z.of_nat y+2<=(256*X)^2).
 { unfold limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*upperP k+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   transitivity ((z+1)^2);[(clear - F H V X Y z;nia)|apply Z.pow_le_mono_l;(clear - H V X z;lia)]. }
 refine (Z.le_trans _ _ _ (BQ_poly y) _).
 transitivity (2048*((256*X)^2)^4).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - apply Z.eq_le_incl. ring.
Qed.
Definition correction k := -20-9*Z.of_nat (upperP k)-3*c2z k.
Lemma gap_scale k y :
 (6<=k)%nat -> (y<=limit (upperP k))%nat ->
 let M:=4^Z.of_nat (clearanceExp k) in
 0<correction k /\ correction k+256*BQ y<=M.
Proof.
 intros K Y M.
 pose proof (P_u k ltac:(lia)). pose proof (lK_Z k ltac:(clear - K;lia)).
 pose proof (cost_poly k y K Y).
 assert (D:M=2^128*(4^Z.of_nat k)^8).
 { unfold M,clearanceExp. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;(clear - K;lia)).
 assert (B:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;(clear - A X;lia)).
 unfold correction,c2z,upperP,Pnx. fold X. lia.
Qed.
End lin3e717_space.

Module lin3e726_scale.
Import lin3e20_zone lin3e35_hcr lin3e38_k2 lin3e39_inst lin3e111_marg lin3e123_tg lin3e223_place lin3e714_train lin3e717_digits.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 kap2K kap3K lam3 lin3e653_start.horizonX lin3e554_source.initialUpper.
Lemma second_poly k y :
 (7<=k)%nat -> (y<=limit (Pnx (upperP k)))%nat ->
 BQ y<=2^91*(4^Z.of_nat k)^8.
Proof.
 intros K Y. pose proof (P_u k ltac:(lia)) as F.
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (V:Z.of_nat (4*Pnx (upperP k)+16)+1<=1024*X) by (unfold upperP,Pnx;lia).
 assert (M:Z.of_nat y+2<=(1024*X)^2).
 { unfold limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*Pnx (upperP k)+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   transitivity ((z+1)^2);[nia|apply Z.pow_le_mono_l;lia]. }
 refine (Z.le_trans _ _ _ (BQ_poly y) _).
 transitivity (2048*((1024*X)^2)^4).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - apply Z.eq_le_incl. ring.
Qed.
Definition adjust k := -20-9*Z.of_nat (Pnx (upperP k))-3*c3z k.
Lemma second_scale k y :
 (7<=k)%nat -> (y<=limit (Pnx (upperP k)))%nat ->
 let M:=4^Z.of_nat (clearanceExp k) in
 0<adjust k /\ adjust k+256*BQ y<=M.
Proof.
 intros K Y M.
 pose proof (P_u k ltac:(lia)). pose proof (lK_Z k ltac:(lia)).
 pose proof (second_poly k y K Y).
 assert (D:M=2^128*(4^Z.of_nat k)^8).
 { unfold M,clearanceExp. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (B:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 unfold adjust,c3z,upperP,Pnx. fold X. lia.
Qed.
End lin3e726_scale.

Module lin3e787_stop.
Import lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay lin3e699_guard lin3e699_bound lin3e699_space lin3e308_factor lin3e134_tok
 lin3e221_full lin3e221_blocks lin3e92_inv lin3e699_pin.
Local Open Scope Z_scope.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom lastTurn measured.
Inductive stopKind := CrossOne | CrossTwo | MergeTwo | CrossThree | CrossFour | MergeFour.
Definition chooseStop k q :=
 let y:=measured k q in let a:=2^pK k in
 if a<=?5*y then CrossOne else
 if a<=?5*1021*y then CrossTwo else
 if a<=?160*1021*y then MergeTwo else
 if a<=?5*256*1021*y then CrossThree else
 if a<=?5*1021*256*1021*y then CrossFour else MergeFour.
Definition stopSpec k i t mode :=
 let one:=enables k i t in
 let two:=enables k (i+2) (S t) in
 let pay:=mergeOK k (i+2) (S t) in
 let three:=enables k (i+4) (S t) in
 let four:=enables k (i+6) (S (S t)) in
 match mode with
 | CrossOne=> ~one
 | CrossTwo=> one /\ ~two
 | MergeTwo=> one /\ two /\ ~pay
 | CrossThree=> one /\ pay /\ ~three
 | CrossFour=> one /\ pay /\ three /\ ~four
 | MergeFour=> fourthFailure k i t
 end.
Lemma crossing_amount k i t : (3<=k)%nat -> valOKh k i (2+t) ->
 (enables k i t <-> 5*amount k i t<2^pK k).
Proof.
 intros K V. unfold enables.
 rewrite (cross_Y k K i (2+t) ltac:(lia) (valOKh_exp k K _ _ V)).
 fold (amount k i t). pose proof (valOKh_valOK k K _ _ V). tauto.
Qed.
Theorem stop_exact k q :
 (6<=k)%nat -> lastTurn k=q ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) (chooseStop k q).
Proof.
 intros K <-. set (q:=lastTurn k).
 destruct (turn_spec k K) as (L & Bad & _). fold q in L,Bad.
 pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (B & C & D & _).
 assert (U:amount k i t=measured k q) by (apply meter_formula).
 assert (Bound:2^pK k<=160*1021*256*1021*measured k q).
 { unfold turnsOK in Bad. apply Z.ltb_ge in Bad. exact Bad. }
 unfold stopSpec,fourthFailure,chooseStop. cbv zeta.
 destruct (Z.leb_spec (2^pK k) (5*measured k q));[rewrite crossing_amount by (try lia;apply V;lia);lia|].
 destruct (Z.leb_spec (2^pK k) (5*1021*measured k q));[rewrite !crossing_amount by (try lia;apply V;(clear - i t;lia));(clear - B H0 H1 U i q t;lia)|].
 destruct (Z.leb_spec (2^pK k) (160*1021*measured k q)).
 { rewrite !crossing_amount,merge_amount by (try lia;apply V;lia). lia. }
 destruct (Z.leb_spec (2^pK k) (5*256*1021*measured k q)).
 { rewrite !crossing_amount,merge_amount by (try lia;apply V;lia). lia. }
 destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*measured k q)).
 - rewrite !crossing_amount,merge_amount by (try lia;apply V;(clear - i t;lia)). lia.
 - unfold fourthFailure. rewrite !crossing_amount,!merge_amount by (try lia;apply V;(clear - i t;lia)). lia.
Qed.
End lin3e787_stop.

Module lin3f01_enter.
Import lin3e221_loop lin3k_phi lin3b2_rle lin3e17_val lin3e221_blocks lin3e787_stop lin3b2_sim lin3d40_bridge lin3e20_den lin3e25_stop lin3b1_jump
 lin3e0_fastphi lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e212_merge lin3e213_pair lin3e221_place lin3e222_pair lin3e308_gate
 lin3e326_tokens lin3e326_convert lin3e368_origin lin3e36_res lin3e36_resK lin3e115_entry lin3e92_inv lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e699_guard.lastTurn.
Definition trainRuns P (w:nat) (Rr:list run) : list run :=
 trainRunsN (dtsN P) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::Rr).
Lemma train_runs P w Rr :
 den (trainRuns P w Rr) 0inf=trainS P (N.of_nat w) (den Rr 0inf).
Proof.
 unfold trainRuns,trainS. rewrite trainRunsN_den,lin3b2_sim.den_app,den_Dd. reflexivity.
Qed.
Definition olderRuns ka (g:nat) (Rr:list run) : list run :=
 rle_cells (lin3s10_core.WOvC (sizeM ka))++(S0,N.of_nat g)::Rr.
Lemma older_runs ka g Rr :
 den (olderRuns ka g Rr) 0inf=olderGap ka g (den Rr 0inf).
Proof.
 unfold olderRuns,olderGap. rewrite WOvR_den. cbn [den]. rewrite Nat2N.id. reflexivity.
Qed.
Lemma cross_fail ka i t :
 3<=ka -> valOKh ka (i+2) (2+t) -> expOK i (2+t) -> ~enables ka (i+2) t ->
 (2^pK ka<=1280*Yq ka i (2+t))%Z.
Proof.
 intros K V E Bad.
 pose proof (proj2 (crossing_amount ka (i+2) t K V)) as H.
 unfold lin3e308_gate.amount in H.
 rewrite (lin3e134_tok.Yq_i2 ka K i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in H.
 destruct (Z_lt_le_dec (5*(256*Yq ka i (2+t))) (2^pK ka)) as [L|L];[exfalso;exact (Bad (H L))|lia].
Qed.
Definition trailIndex ka h := pairBase ka false h+2.
Lemma slot_index ka h :
 i0K ka+4<=firstIndex false h ->
 4<=trailIndex ka h /\ firstIndex false h=i0K ka+trailIndex ka h /\
 i4K ka (pairBase ka false h)=i0K ka+(trailIndex ka h-2) /\
 i0K ka+(trailIndex ka h-2)+2=firstIndex false h.
Proof. unfold trailIndex,pairBase,i4K. lia. Qed.
Theorem placed_trail n h t w l Rr c nn :
 let ka:=level n in let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex false h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n false h t (Placed w) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (6*Lp (PK ka)))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (6*Lp (PK ka))) [] (trainRuns (PK ka) w Rr)
   (restAt ka false (cntA (S n) false) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & _ & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_index ka h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[rewrite LpF_eq,LpN_eq;lia|].
 unfold walking. rewrite E,<-train_runs.
 replace (N.of_nat (6*Lp (PK ka)+2)) with (N.of_nat (6*Lp (PK ka))+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
Theorem returned_trail n h t m l Rr c nn :
 let ka:=level n in let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex false h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n false h t (Returned m) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (m+3))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (m+3)) [] Rr
   (restAt ka false (cntA (S n) false) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & M & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_index ka h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[exact (ample_trail _ _ K M)|].
 unfold walking. rewrite E.
 replace (N.of_nat (5+m)) with (N.of_nat (m+3)+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
End lin3f01_enter.

Module lin3i09_seed.
Import Individual62 lin3e259_index lin3e695_law lin3e696_last.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma full_first k C : C mod 2=0 -> rootFull k C -> rootFirst k C.
Proof.
 intros E H. left. unfold rootFull in H. cbv zeta in H. cbv zeta.
 assert (M:markerAt 2 C=C/2).
 { unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 rewrite M in H. exact H.
Qed.
End lin3i09_seed.

Module lin3ex5_tie.
Import Znumtheory lin3e27_geo lin3e83_law lin3e699_pin.
Local Open Scope Z_scope.
Lemma pow2_div a b : 0<=b<=a -> (2^b | 2^a).
Proof. intro H. exists (2^(a-b)). rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma small_multiple v e : 0<=v -> (2^v | e) -> Z.abs e<2^v -> e=0.
Proof.
 intros V [c ->] H. pose proof (Z.pow_pos_nonneg 2 v ltac:(lia) V) as P. rewrite Z.abs_mul,(Z.abs_eq (2^v)) in H by lia.
 destruct (Z.eq_dec c 0) as [->|N];[ring|]. nia.
Qed.
Lemma lam2_split n : 0<=n -> lam2^n=2^(16*n)*1021^(2*n).
Proof. intro N. rewrite !Z.pow_mul_r by lia. rewrite <-Z.pow_mul_l. reflexivity. Qed.
Lemma rel1021 : rel_prime 1021 2.
Proof. apply Zgcd_1_rel_prime. reflexivity. Qed.
End lin3ex5_tie.
