(* 10 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb d44_to_e24_end_p1 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e12_to_e17_bval e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e224_to_e483_uniform
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_h81_walk e252_to_e391_range e259_to_i38_budget
 e26_to_e485_digits e27_to_e38_up e27_to_xv8_fall e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law
 e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e491_to_e706_join
 e499_to_e512_hit e516_to_e715_compare e51_to_e93_frz e547_to_h17_limit e565_to_exv_law e586_to_e762_edge e629_to_e636_short e630_to_e674_lift
 e644_to_e648_wide e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom
 e725_space_to_space e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e74_to_e196_spill e766_to_xt2_walk e774_to_xf2_cut
 e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step f14_to_v07_marg f14_to_v16_word f17_to_h93_rows i03_to_zf0_contact i04_to_w08_occ i04_to_x47_face
 i12_to_w12_guards i24_to_x05_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x05_site.
Import List lin3e221_loop lin3e526_path lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e548_cut lin3e504_hist lin3e257_measured
 lin3e671_law lin3e696_return lin3e669_origin lin3e669_align lin3e669_first lin3e669_entry lin3e672_lean lin3e20_zone lin3e525_bridge lin3e259_index
 lin3e573_order lin3v09_root lin3e716_rear lin3e716_turn lin3e716_iter lin3e786_fields lin3x05_slot lin3x05_one lin3e673_left lin3e540_touch
 lin3e700_space lin3e699_guard lin3e699_bound lin3e712_rest lin3e720_second lin3e730_pass lin3e786_switch lin3e787_shift lin3e787_stop lin3e787_site
 lin3e696_rise lin3x05_three lin3e696_room lin3e695_base lin3e699_close.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_site.fourthAge rowPrice lin3e550_first.firstPrice lin3e584_row.profile
 rowFund atDate lin3e502_date.first_date lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP
 afterLean behindLean lin3e675_turn.canTurn lin3e675_zero.fitsRow freeAt lin3h17_e546_gate.rootLimit occBottom rootDate lastTurn lastRoom rearAfter
 lin3e594_prefix.passGaps lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL secondToll lin3e787_pair.pairSite
 beforeShift lin3e720_land.slots.
Local Transparent lin3e668_wrap.extended.
Definition occRear k U :=
 let C:=S (rootDate k) in
 rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) (S (lastTurn k-C)) (occBottom k U).
Definition occCase k :=
 let C:=rootDate k in let x:=valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) in
 (C mod 4=1 /\ occupiedPrice k C) \/
 (C mod 4=3 /\ mergePrice k C /\ (x<=4*4^Z.of_nat (upperP k))%Z /\ secondToll k=true).
Lemma occ_next k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 ->
 forall t,canKeep d r (S C+t) (savedCount d r (S C) (markerAt 2 (S C)) t).
Proof.
 intros d r K F Odd t. destruct (bottom_ready k K) as [V A].
 rewrite (lin3x05_slot.mark_odd C Odd). destruct (root_next k C K F) as [W H].
 refine (keep_later d r (S C) (markerAt 2 C) 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia)) _ W H (root_later k C K F) t).
 unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia.
Qed.
Local Opaque previousGaps.
Local Transparent rearAfter freeAt atDate.
Definition occSite n U dst :=
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 (secondToll k=true -> startTwo k (rowBase k U)) /\
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\ selected n q (occRear k U) mode dst.
End lin3x05_site.

Module lin3x05_slotg.
Import lin3e20_zone lin3e35_kap lin3e223_place lin3e257_measured lin3e669_origin lin3e715_saved lin3e27_geo lin3e720_land lin3e722_price
 lin3e724_origin lin3e724_tok lin3e668_law lin3e257_gate lin3e505_pay lin3e548_cut lin3e504_hist lin3e38_lvl lin3e259_index lin3i09_slots
 lin3e549_second lin3e549_bounds lin3e557_fields lin3e507_seq lin3e551_gap lin3e271_full lin3e38_k2 lin3e42_fast lin3x05_slot lin3x05_carry.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma quarter k : upperP k mod 4=0.
Proof. apply Nat.Lcm0.mod_divide. exists (PK k+2). unfold upperP,Pnx. lia. Qed.
End lin3x05_slotg.

Module lin3x05_guard.
Import lin3e9_unit lin3e714_train lin3e718_law lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero
 lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e663_rate lin3e720_land lin3f16_older.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Definition contact k := let C:=rootDate k in valueAt (lowD k 3) (due k 0) C (markerAt 2 C).
Theorem occ_layers k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> 0<wideMarker d r q -> C mod 2=1 -> (contact k<=AP (dP d))%Z ->
 S C<q /\ lin3v13_scan.guardsV d r (S C) (markerAt 2 (S C)) (S (q-S C)).
Proof.
 intros C d r q K Lm Odd XA.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A]. fold d r in V.
 assert (Pos:forall a,a<=q-S C -> 0<wideMarker d r (S C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (S C+a) 0 (q-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (S C+a+(q-(S C+a))) with q in I by lia. lia. }
 assert (MC:markerAt 2 (S C)=markerAt 2 C) by exact (lin3x05_slot.mark_odd C Odd).
 assert (Mb:markerAt 2 C<=C /\ 2*markerAt 2 C<=C+1).
 { unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (proj1 (Nat.div_exact (C+1) 2 ltac:(lia))).
   pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod C 2 ltac:(lia)). lia. }
 split;[lia|].
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r,MC. apply lin3e725_tag.tags_before;[exact (lin3i49_form.plain_root k K)|exact (proj1 Mb)|].
     intros j Hj. pose proof V as (D & _ & Cap & _).
     refine (Z.le_trans _ _ _ (mark_order d r C j C (markerAt 2 C) D Cap ltac:(lia) (proj1 Mb) (le_n _) ltac:(lia)) XA).
   + rewrite Nat.add_succ_r. exact (previous_valid k (S C+a) K).
 - destruct a as [|a];cbn [savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Ready 0) as (_ & Fit & _). cbn [savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S C)) (markerAt 2 (S C))) as [Lt|Ge];[left;exact Lt|right].
     split;[lia|exact Y].
   + left. left. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
Lemma case_cap k : 6<=k -> lin3x05_site.occCase k -> (contact k<=AP (dP (lowD k 3)))%Z.
Proof.
 intros K [(_ & (_ & R))|(_ & (_ & _ & X) & _)];[|exact X].
 exact (lin3e772_bounds.below_ceiling _ _ _ (proj1 (proj2 (proj1 (bottom_ready k K)))) R).
Qed.
End lin3x05_guard.

Module lin3w22_mid.
Import List lin3e27_geo lin3e38_sz lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e555_order
 lin3e573_order lin3e669_origin lin3e671_law lin3i04_start lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg.
Local Open Scope Z_scope.
Local Opaque startMass limitMass root_power base_power kap2K pK lin3e9_unit.AP N1 N2 cL20 lin3e38_fin.M2K lin3h15_e504_hist.due upperP vL capital lowD.
Theorem part_mass k G a b : (6<=k)%nat -> 64<=pK k -> 0<=G -> 0<=a -> 0<b -> (a*G+b)*Yq k 20 5*N1<=b*(N2*base_power k) -> a*G*startMass k<=b*limitMass k.
Proof.
 intros K P N A0 B0 H. pose proof (Z.div_mod (a*G+b) b ltac:(lia)) as D. pose proof (Z.mod_pos_bound (a*G+b) b B0) as M.
 set (I:=(a*G+b)/b) in *.
 assert (GI:a*G<=b*I) by lia.
 assert (I0:0<=I).
 { apply Z.div_pos;[pose proof (Z.mul_nonneg_nonneg _ _ A0 N);lia|exact B0]. }
 assert (YN:0<=Yq k 20 5*N1).
 { apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (yq_pos k K))|vm_compute;discriminate]. }
 assert (T:I*Yq k 20 5*N1<=N2*base_power k).
 { apply (proj2 (Z.mul_le_mono_pos_l _ _ b B0)). refine (Z.le_trans _ _ _ _ H).
   replace (b*(I*Yq k 20 5*N1)) with (b*I*(Yq k 20 5*N1)) by ring. replace ((a*G+b)*Yq k 20 5*N1) with ((a*G+b)*(Yq k 20 5*N1)) by ring.
   apply Z.mul_le_mono_nonneg_r;[exact YN|lia]. }
 pose proof (sharp_limit k I ltac:(lia) P I0 T) as S.
 assert (S0:0<=startMass k).
 { rewrite start_form. pose proof (due_nn k K). pose proof (kap_nn k K). lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ S0 GI) as Q.
 pose proof (Z.mul_le_mono_nonneg_l _ _ b (Z.lt_le_incl _ _ B0) S) as R. rewrite Z.mul_assoc in R. exact (Z.le_trans _ _ _ Q R).
Qed.
Lemma gain_nn C m : 0<=gainAt lam2 C m.
Proof. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. Qed.
Lemma upper_big k : (6<=k)%nat -> 2^20*(12*Z.of_nat (upperP k)+20)<=4^Z.of_nat (upperP k).
Proof. intro K. apply tiny_pad. pose proof (reg_row k K) as R. unfold RegSz in R. lia. Qed.
Definition midBand k : Prop := lin3e774_residue.middle (dP (lowD k 3)) (lin3x05_guard.contact k).
End lin3w22_mid.

Module lin3xe3_root.
(* The child's root contact when the toll is missed at a root date C = 3 mod 4 (AP < x < toll), in the band 8.63 X <= x <= 8.656 X of lin3xe3_num. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e573_order
 lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free
 lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR secondOut lin3e540_touch.atDate.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Definition rootAtB n (B:list run) dst :=
 let k:=level n in let C:=S (rootDate k) in let d:=low k in let r:=seed k in
 exists R w,onRoot n R C w dst /\ kept d r C (markerAt 2 C) R w B.
Lemma big_up k : 6<=k -> 976<=upperP k.
Proof. intro K. exact (proj1 (proj1 (lin3e42_fast.regA_PL k 1 ltac:(lia)))). Qed.
Lemma toll_three P : lin3e38_sz.RegSz P -> (tollL P<=3*AP P)%Z.
Proof.
 intro R. pose proof (lin3e38_sz.AP_R P R) as A. pose proof (lin3e38_sz.UK_R P R) as B. pose proof (lin3e108_end.UKg_C P) as U.
 pose proof (lin3e38_sz.L_A P R) as L. pose proof (lin3e38_sz.n_A P R) as N0. pose proof (lin3e38_sz.A_big P R) as Bg.
 change (tollL P) with (lin3d25_window.UoN P+lin3s6_kd.KdC P)%Z. lia.
Qed.
Section Contact.
Variables (k C:nat).
Hypothesis K : 6<=k.
Hypothesis F : lin3e548_cut.firstOver k C.
Hypothesis Odd : C mod 2=1.
Local Notation d := (low k).
Local Notation r := (seed k).
Local Notation m := (markerAt 2 C).
Local Notation x := (valueAt d r C m).
Hypothesis Pr : (AP (dP d)<x<tollL (dP d))%Z.
Lemma half_facts : m=S (C/2) /\ C/2<C /\ C/2<=C-1 /\ C=S (C-1) /\ m<=C /\ 2*m=S C.
Proof using K Odd.
 unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as E. rewrite Odd in E.
 assert ((C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia). lia.
Qed.
Lemma early_bounds i : i<m -> (dlo d<=valueAt d r C i<=AP (dP d))%Z.
Proof.
 intro I. destruct (bottom_ready k K) as [V Rap]. pose proof V as (D & Reg & Cap & Low).
 destruct half_facts as (E1 & E2 & E3 & E4 & _ & _).
 split;[exact (floor_value _ _ C i V ltac:(lia))|].
 refine (Z.le_trans _ _ _ (mark_order _ _ C i C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) _).
 pose proof Pr as Q. rewrite E1 in Q. rewrite (lin3e717_cap.mark_across _ _ C (C/2) D E2) in Q.
 pose proof (lin3e665_align.aged_mark d r (C-1) (C/2) D E3) as Ag. rewrite <-E4 in Ag.
 pose proof (floor_value _ _ (C-1) (C/2) V E3) as Fl.
 pose proof (proj1 (proj2 (proj2 (proj2 D)))) as LO.
 destruct Rap as (Lam & Kap & _). pose proof (toll_three _ Reg) as T3.
 revert Ag Q. generalize (valueAt d r C (C/2)). revert Fl. generalize (valueAt d r (C-1) (C/2)). intros w Fl v Ag Q.
 assert (W0:(0<=w)%Z) by (exact (Z.le_trans _ _ _ LO Fl)).
 assert (X:(16*w<=v)%Z) by (clear - Ag Lam Kap W0;nia). clear - X Q T3 W0. lia.
Qed.
Lemma early_paid : lin3e594_pass.paidSteps d r C m /\ lin3e664_solid.intact d r (S C) m.
Proof.
 destruct (bottom_ready k K) as [V _]. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3e323_land.bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & _ & Gap).
 split.
 - intros i I. split;[exact (Z.le_trans _ _ _ LO (proj1 (early_bounds i I)))|].
   exact (bottom_land k C C i K F (le_n _) (Nat.lt_le_incl _ _ I) (early_bounds i I)).
 - unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (early_bounds i ltac:(lia))).
Qed.
Lemma root_residue : (x mod lin3e9_inv.mZ (dh d)=dc d)%Z.
Proof.
 pose proof (bottom_age k C K F) as Age. destruct half_facts as (E1 & E2 & E3 & E4 & E5 & E6).
 rewrite bottom_price by lia. exact (proj2 (lin3e504_class.marker_class k (S C) m ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
End Contact.
End lin3xe3_root.

Module lin3xe3_bottom.
(* the fold reading of the second lean rear (markers six P, 3D+12, six (P-1), six (P-2), 3o-12, six (P-3), train P-3 with rest g,
   train P-1 with the fee, word with the saved gap): register E to one, size growth 4P+10. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick
 lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation Lp := lin3k_phi.Lp.
Local Opaque p4 BQ.
Lemma fine_cost p q :
 128<=p -> q<=limit p -> (1048576*BQ q<=p4 p)%Z.
Proof.
 intros P Q. unfold limit in Q. pose proof (Nat.div_mod p 2 ltac:(lia)). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)). set (x:=(p/2)%nat).
 pose proof (pow4_grow x ltac:(unfold x;lia)) as A.
 change (2^43)%Z with 8796093022208%Z in A.
 pose proof (half_square p) as D. fold x in D.
 pose proof (BQ_poly q) as F.
 assert (L:(Z.of_nat q+2<=100*(Z.of_nat x+2)^2)%Z).
 { assert (T:(4*p+16+1<=10*(x+2))%nat) by (unfold x;lia).
   rewrite Nat.pow_2_r in Q. apply Nat2Z.inj_le in Q. rewrite Nat2Z.inj_mul in Q.
   assert (S1:((Z.of_nat (4*p+16)+1)^2<=(10*(Z.of_nat x+2))^2)%Z)
    by (apply Z.pow_le_mono_l;lia).
   clear A D F. set (z:=Z.of_nat (4*p+16)) in *. nia. }
 assert (B:((Z.of_nat q+2)^4<=(100*(Z.of_nat x+2)^2)^4)%Z)
   by (apply Z.pow_le_mono_l;lia).
 assert (C:(0<=(Z.of_nat x+2)^4)%Z) by (apply Z.pow_nonneg;lia).
 assert (Sq:((8796093022208*(Z.of_nat x+2)^4)*(8796093022208*(Z.of_nat x+2)^4)<=
   2*p4 x*(2*p4 x))%Z) by (apply Z.mul_le_mono_nonneg;lia).
 replace ((100*(Z.of_nat x+2)^2)^4)%Z with
   (100000000*((Z.of_nat x+2)^4*(Z.of_nat x+2)^4))%Z in B by ring.
 replace (2*p4 x*(2*p4 x))%Z with (4*(p4 x*p4 x))%Z in Sq by ring.
 rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
Lemma rejoin_two r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> (BQ q<=X)%Z -> 2<=q ->
 margin r X KV h q 2 s -> (BQ q<=Z.of_N g)%Z -> (Z.of_N g+17<=224*X)%Z ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros R Y D Q F A B.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=2) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X0 & V & W).
 exists d. split;[exact X0|]. split.
 - eapply vmk_sk;[exact X0|exact F|]. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (lin3xs6_rel.dn r*zl (KV,hd,q,I)<=lin3xs6_rel.nu r*(m-256*X))%Z in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*X))%Z.
   lin3xs6_rel.resc.
Qed.
Lemma mark_any r X h q b s g :
 (1<=r)%Z -> margin r X KE h q b s -> (BQ q<=X)%Z -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N g)%Z -> (Z.of_N g<=64*X)%Z -> exists d,vmk s g=Some d /\ margin r X KE h (S q) (rN g) d.
Proof.
 intros R M A B Q L U. refine (bank_marker r X KE h q b s g R A B Q ltac:(discriminate) M _ U).
 pose proof (BQ_ge q) as Z0. unfold mkGc. destruct b as [|[|[|[|[|b]]]]];lia.
Qed.
Lemma six_at j : Z.of_N (N.of_nat (6*Lp j))=(6*Z.of_N (LpN j))%Z.
Proof. rewrite lin3b1_jump.LpN_eq. lia. Qed.
Lemma six_as j : N.of_nat (6*Lp j)=sixGap j.
Proof. apply N2Z.inj. rewrite six_at,lin3xe3_num.six_val. reflexivity. Qed.
End lin3xe3_bottom.

Module lin3x93_slotg.
Import lin3e223_place lin3e257_measured lin3e669_origin lin3e715_saved lin3e27_geo lin3e720_land lin3e722_price lin3e724_origin lin3e668_law
 lin3e257_gate lin3e505_pay lin3e548_cut lin3e504_hist lin3e38_lvl lin3e259_index lin3i09_slots lin3e549_second lin3e549_bounds lin3e557_fields
 lin3e507_seq lin3e551_gap lin3e271_full lin3e38_k2 lin3e42_fast lin3x05_slot lin3x05_carry lin3x05_slotg lin3x93_wide.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma root_wideW k C :
 let x:=exitPay k C (markerAt 2 C) in 6<=k -> 3<=C -> (2*x<=11*4^Z.of_nat (upperP k))%Z -> widePriceW (upperP k) x.
Proof.
 intros x K L X.
 assert (J:markerAt 2 C<C).
 { unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia. }
 split;[exact (pay_floor k C (markerAt 2 C) K ltac:(lia) ltac:(lia))|]. split;[exact X|].
 unfold x. rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)). exact (lin3e715_saved.marker_digit k C _ K J).
Qed.
Theorem next_richW k u :
 let d:=rootAge u in
 6<=k -> firstOver k (callDate u) -> (2*exitPay k (callDate u) (S (S d))<=11*4^Z.of_nat (upperP k))%Z ->
 richTokenW (upperP k) (normalGap k (S u)).
Proof.
 intros d K F X. pose proof (over_token k u K) as T. cbv zeta in T. fold d in T.
 assert (EC:callDate u=2*d+3) by (unfold callDate,d,rootAge;lia).
 assert (Mk:S (S d)=markerAt 2 (callDate u)) by (rewrite EC;unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia).
 replace (normalGap k (S u)) with (lin3e257_div.token (upperP k) (exitPay k (callDate u) (S (S d))) (fee k d)-2)%Z by lia.
 rewrite Mk in X |- *. pose proof (root_wideW k (callDate u) K ltac:(unfold callDate;lia) X) as Wx.
 change (fee k d) with (train_cost (upperP k) (exitPay k (2*d+1) (S d)) (exitPay k (2*d+2) (S d))).
 refine (wide_bandW (upperP k) _ _ _ (regA_PL k 1 ltac:(lia)) (quarter k) _ _ Wx).
 - replace (S d) with (markerAt 2 (2*d+1)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 0);lia).
   exact (earlier k (callDate u) (2*d+1) K F ltac:(unfold d,rootAge;lia) ltac:(lia)).
 - replace (S d) with (markerAt 2 (2*d+2)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 1);lia).
   exact (earlier k (callDate u) (2*d+2) K F ltac:(unfold d,rootAge;lia) ltac:(lia)).
Qed.
Theorem slot_threeW k C :
 let x:=exitPay k C (markerAt 2 C) in
 6<=k -> firstOver k C -> 12<=C -> C mod 4=3 -> (2*x<=11*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3).
Proof.
 intros x K F L M X. pose proof (call_date C L M) as CD. set (u:=S (finalCall C)) in *.
 rewrite (slots_next k C L M). fold u. split;[|reflexivity]. unfold lin3i42_link.botOKG.
 split;[|exact Logic.I].
 assert (Mk:S (S (rootAge u))=markerAt 2 C).
 { rewrite CD. unfold markerAt,callDate,rootAge. cbn [Nat.sub]. rewrite Nat.add_0_l. apply (Nat.div_unique _ _ _ 0);lia. }
 apply rich_taggedW. apply next_richW;[exact K|rewrite <-CD;exact F|].
 rewrite Mk,<-CD. exact X.
Qed.
End lin3x93_slotg.

Module lin3xe4_layers.
(* The guard of the layers of the occupied root row. The cap is asked of the marker C/2 (the last one kept), not of the contact. *)
Import lin3e9_unit lin3e714_train lin3e718_law lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero
 lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e663_rate lin3e720_land lin3f16_older.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Theorem miss_layers k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> 0<wideMarker d r q -> C mod 2=1 -> (valueAt d r C (C/2)<=AP (dP d))%Z ->
 S C<q /\ lin3v13_scan.guardsV d r (S C) (markerAt 2 (S C)) (S (q-S C)).
Proof.
 intros C d r q K Lm Odd XA.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A]. fold d r in V.
 assert (Pos:forall a,a<=q-S C -> 0<wideMarker d r (S C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (S C+a) 0 (q-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (S C+a+(q-(S C+a))) with q in I by lia. lia. }
 assert (MC:markerAt 2 (S C)=markerAt 2 C) by exact (lin3x05_slot.mark_odd C Odd).
 assert (Mb:markerAt 2 C<=C /\ 2*markerAt 2 C<=C+1).
 { unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (proj1 (Nat.div_exact (C+1) 2 ltac:(lia))).
   pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod C 2 ltac:(lia)). lia. }
 split;[lia|].
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r,MC. apply lin3e725_tag.tags_before;[exact (lin3i49_form.plain_root k K)|exact (proj1 Mb)|].
     intros j Hj. pose proof V as (D & _ & Cap & _).
     assert (Mh:markerAt 2 C=C/2+1).
     { unfold markerAt. symmetry. apply (Nat.div_unique (C+1) 2 (C/2+1) 0);[lia|]. pose proof (Nat.div_mod_eq C 2). lia. }
     pose proof (Nat.Div0.mul_div_le C 2) as Hc.
     refine (Z.le_trans _ _ _ (mark_order d r C j C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) XA).
   + rewrite Nat.add_succ_r. exact (previous_valid k (S C+a) K).
 - destruct a as [|a];cbn [savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Ready 0) as (_ & Fit & _). cbn [savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S C)) (markerAt 2 (S C))) as [Lt|Ge];[left;exact Lt|right].
     split;[lia|exact Y].
   + left. left. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
End lin3xe4_layers.

Module lin3xv5_slot.
(* The slots after a root at C = 1 mod 4 for a contact up to 6 * 4^P. *)
Import lin3e223_place lin3e257_measured lin3e669_origin lin3e715_saved lin3e27_geo lin3e720_land lin3e722_price lin3e724_origin lin3e668_law
 lin3e257_gate lin3e505_pay lin3e548_cut lin3e504_hist lin3e38_lvl lin3e259_index lin3i09_slots lin3e549_second lin3e549_bounds lin3e557_fields
 lin3e507_seq lin3e551_gap lin3e271_full lin3e38_k2 lin3e42_fast lin3x05_slot lin3x05_carry lin3x05_slotg lin3x93_wide lin3xv5_poly.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma root_wideV k C :
 let x:=exitPay k C (markerAt 2 C) in 6<=k -> 3<=C -> (x<=6*4^Z.of_nat (upperP k))%Z -> widePriceV (upperP k) x.
Proof.
 intros x K L X.
 assert (J:markerAt 2 C<C).
 { unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia. }
 split;[exact (pay_floor k C (markerAt 2 C) K ltac:(lia) ltac:(lia))|]. split;[exact X|].
 unfold x. rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)). exact (lin3e715_saved.marker_digit k C _ K J).
Qed.
Theorem slot_oneV k C :
 let x:=exitPay k C (markerAt 2 C) in
 6<=k -> firstOver k C -> 12<=C -> C mod 4=1 -> (x<=6*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3).
Proof.
 intros x K F L M X. pose proof (root_wideV k C K ltac:(lia) X) as Wx. fold x in Wx.
 pose proof (launch_one C L M) as E.
 pose proof (slots_two k (S C) ltac:(lia) (mod_next C 1 M ltac:(lia))) as S2.
 rewrite (final_same C L ltac:(lia)) in S2. cbv zeta in S2.
 set (u:=S (finalCall C)) in *. set (v:=launch u) in *.
 assert (U:4*u+7<C) by (rewrite E;unfold v,launch;lia).
 assert (J:S (markerAt 2 v)=markerAt 2 C).
 { rewrite E. unfold markerAt,v,launch.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (Xe:outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))=x).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)). rewrite J. unfold x,lin3h15_e505_pay.exitPay. rewrite E at 2. reflexivity. }
 rewrite Xe in S2. rewrite S2. split;[|reflexivity]. unfold lin3i42_link.botOKG.
 pose proof (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)) as A0.
 pose proof (return_price k C u K F U) as Rt. pose proof (regA_PL k 1 ltac:(lia)) as R. change (PL k 1) with (upperP k) in R.
 pose proof (wide_savedV (upperP k) _ x _ R (quarter k) A0 Wx (rich_richW _ _ Rt)) as S0. cbv zeta in S0.
 split;[reflexivity|]. split;[exact (quarter k)|]. split;[exact (wide_middleV _ _ R (quarter k) Wx)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
End lin3xv5_slot.

Module lin3xh1_guard.
(* The slots and the row guard behind an occupied root whose contact is at most 11/2 of 4^P (15 A <= 330 * 4^P in the charge), off the line, for every
   level k. *)
Import lin3e9_unit lin3e714_train lin3e718_law lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero
 lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e663_rate lin3e720_land lin3f16_older.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Theorem slots_w k :
 let C:=rootDate k in 6<=k -> 12<=C -> C mod 2=1 -> (2*lin3x05_guard.contact k<=11*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 (C mod 4=1 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3) \/
  C mod 4=3 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3)).
Proof.
 intros C K L Odd X. pose proof (root_date k K) as F. fold C in F.
 assert (XE:(2*lin3e505_pay.exitPay k C (markerAt 2 C)<=11*4^Z.of_nat (upperP k))%Z).
 { unfold lin3h15_e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 assert (M:C mod 4=1 \/ C mod 4=3).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)). lia. }
 destruct M as [M|M].
 - destruct (lin3xv5_slot.slot_oneV k C K F L M ltac:(pose proof (Z.pow_nonneg 4 (Z.of_nat (lin3e223_place.upperP k)) ltac:(lia)) as F4;clear - XE F4;lia)) as [A B]. exact (conj A (or_introl (conj M B))).
 - destruct (lin3x93_slotg.slot_threeW k C K F L M XE) as [A B]. exact (conj A (or_intror (conj M B))).
Qed.
End lin3xh1_guard.
