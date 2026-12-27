(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb d27_to_e65_tail d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train
 e110_to_h08_path e111_to_e612_bound e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide
 e227_to_e335_child e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits
 e27_to_e38_up e27_to_xv8_fall e305_to_e311_small e307_to_xi2_seed e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e39_to_w08_pow
 e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e547_to_h17_limit
 e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_h22_four e713_to_e722_cap
 e714_to_x04_gap e725_space_to_space e732_to_v12_mid e734_to_x03_tape e735_band_to_full e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall
 e74_to_e196_spill e766_to_xt2_walk e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj ex6u_to_xb1_scan ex6u_to_xt1_lroot ex6u_to_xt1_lscan
 exi_to_exk_root exv_to_xy0_read f17_to_h93_rows i03_to_v13_slot i03_to_zf0_contact i04_to_x47_face i12_to_w12_guards i24_to_x05_three i42_to_xy3_slot
 w22_to_xh1_guard x07_to_x29_debris x11_to_xt2_root x11_to_xx1_num xi2_to_xt2_prod.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x11_guard.
Import List Znumtheory Zpow_facts lin3e27_geo lin3d25_window lin3e35_kap lin3e9_unit lin3e9_inv lin3f10_guard lin3e221_loop lin3e93_sweep
 lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e288_reserve lin3e42_fast lin3e525_tick lin3h17_e512_turn
 lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lin3e227_relay.balanceAt.
Local Transparent lin3e675_zero.fitsRow.
Lemma third_marker d r u j : lin3e41_tow.LvD d -> (0<=dkap d)%Z -> (3<=dlam d)%Z -> S j<=u -> (0<=valueAt d r u (S j))%Z -> (3*valueAt d r u j<=valueAt d r u (S j))%Z.
Proof.
 intros D Kp L J Pos. pose proof (lin3e573_order.mass_mark d r u j D ltac:(clear - J;lia)) as A. pose proof (lin3e573_order.mass_mark d r u (S j) D J) as B.
 assert (G:(lin3e555_order.gainAt (dlam d) u (S j)*dlam d=lin3e555_order.gainAt (dlam d) u j*lin3e27_geo.muL (dlam d))%Z).
 { unfold lin3e555_order.gainAt. replace (u-j) with (S (u-S j)) by (clear - J;lia). rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by (clear;lia). ring. }
 set (l:=dlam d) in *. set (c:=lin3e573_order.capital d r) in *.
 assert (E:((lin3e573_order.capital d (valueAt d r u (S j)))*l=(lin3e573_order.capital d (valueAt d r u j))*(4*l-3))%Z).
 { rewrite A,B. unfold lin3e27_geo.muL in G.
   replace (lin3e555_order.gainAt l u (S j)*c*l)%Z with (lin3e555_order.gainAt l u (S j)*l*c)%Z by ring. rewrite G. ring. }
 unfold lin3e573_order.capital,lin3e27_geo.vL in E. fold l in E.
 revert E Pos Kp L. generalize (valueAt d r u (S j)) (valueAt d r u j) (dkap d) l. clear. intros y x k l E Pos Kp L.
 destruct (Z.le_gt_cases (3*x) y) as [Z|Z];[exact Z|exfalso].
 assert (X0:(0<=x)%Z) by lia.
 assert (P1:(0<=x*(l-3))%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (P2:(0<(l-1)*(x*(l-3)+l+3*k))%Z) by (apply Z.mul_pos_pos;lia).
 assert (P3:(((l-1)*y+k)*l<=((l-1)*(3*x-1)+k)*l)%Z).
 { apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.add_le_mono_r. apply Z.mul_le_mono_nonneg_l;lia. }
 rewrite E in P3. assert (P4:(((l-1)*x+k)*(4*l-3)-((l-1)*(3*x-1)+k)*l=(l-1)*(x*(l-3)+l+3*k))%Z) by ring. lia.
Qed.
End lin3x11_guard.

Module lin3x29_guard.
Import List Znumtheory Zpow_facts lin3k_phi lin3d25_window lin3e57_fun lin3e35_kap lin3e35_hcr lin3e15_cross lin3e9_unit lin3b1_jump lin3s7_blk
 lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e525_tick lin3h17_e512_turn.
Local Open Scope nat_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation markerAt := lin3e259_index.markerAt.
Local Opaque lin3e227_relay.balanceAt.
Section Lean.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation C := (4*m+12).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Local Notation H0 := (@lin3h17_e512_turn.refund true ka (2*m+4)).
Hypothesis K : 7<=ka.
Hypothesis LR : lin3x10_leanroot.leanRootAt n m.
Lemma pl0 : lin3e725_tag.plainRow d0 r0.
Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 (PeanoNat.Nat.lt_le_incl _ _ K) x).
Qed.
Lemma class_x : (APz P0<x0<tollL P0)%Z.
Proof. exact (proj1 (proj2 (proj2 LR))). Qed.
Lemma mark_c : markerAt 2 C=2*m+6.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (C+1) 2 (2*m+6) 1) by (clear;lia). reflexivity. Qed.
Lemma half_s : S C/2=2*m+6.
Proof. symmetry. apply (Nat.div_unique (S C) 2 (2*m+6) 1);clear;lia. Qed.
Lemma lean_prices : forall j,j<2*m+6 -> (valueAt d0 r0 C j<=APz (dP d0))%Z.
Proof.
 intros j Hj. pose proof (proj1 pl0) as V. pose proof V as (D & _ & Cap & _).
 pose proof class_x as (X1 & X2). rewrite mark_c in X1,X2.
 pose proof (lin3x10_mergeroot.toll_three P0 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as T3.
 pose proof (lin3h98_mass.ap_low P0 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as Al.
 assert (A0:(0<=APz P0)%Z).
 { pose proof (Z.pow_le_mono_r 4 2 (Z.of_nat P0) ltac:(clear;lia)) as W. change (4^2)%Z with 16%Z in W.
   specialize (W ltac:(unfold upperP,Pnx;clear;lia)). clear - W Al. lia. }
 assert (T:(3*valueAt d0 r0 C (2*m+5)<=valueAt d0 r0 C (S (2*m+5)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|rewrite (lin3h95_root.root_kap ka 3);exact (lin3e305_room.kap_all ka 0 ltac:(clear - K;lia))|rewrite (lin3h95_root.root_lam ka 3);vm_compute;discriminate|clear;lia|].
   replace (S (2*m+5)) with (2*m+6) by (clear;lia). clear - X1 A0. lia. }
 replace (S (2*m+5)) with (2*m+6) in T by (clear;lia).
 pose proof (lin3e573_order.mark_order d0 r0 C j C (2*m+5) D Cap ltac:(clear - Hj;lia) ltac:(clear;lia) (le_n _) ltac:(clear - Hj;lia)) as O.
 change (dP d0) with P0. clear - O T X2 T3. lia.
Qed.
Lemma early_at (v j:nat) : 2<=v -> v<C -> j=markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due true ka v) j).
Proof. intros L U ->. exact (lin3h99_price.early_gen ka v K L (proj1 LR v U)). Qed.
Theorem refund_three : (4*p4 (Pnx P0)<=Z.of_N H0<=32*p4 (Pnx P0))%Z /\ (Z.of_N H0 mod 4=3)%Z.
Proof.
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & _).
 exact (lin3h99_price.refund_gen ka (2*m+4) (lin3i43_rslot.reg_rootG ka K) (lin3i43_rslot.four_rootG ka)
   (early_at (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)).
Qed.
Hypothesis Band : (8*4^Z.of_nat P0<x0<=9*4^Z.of_nat P0)%Z.
Lemma big_p : 976<=P0.
Proof. exact (proj1 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))). Qed.
Theorem lean_fall : lin3e716_rear.fall d0 x0=P0-1.
Proof.
 unfold lin3e716_rear.fall. change (dP d0) with P0. rewrite lin3e108_end.UKg_C.
 pose proof class_x as (X1 & X2).
 pose proof (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia)) as Rg. change (lin3e38_sz.RegSz P0) in Rg.
 pose proof (lin3h78_wide.ap_form _ Rg) as Af. pose proof (lin3h78_wide.toll_form _ Rg) as Tf.
 change (lin3d25_window.UoN P0+lin3s6_kd.KdC P0)%Z with (tollL P0).
 pose proof big_p as B.
 assert (Hu:(0<=Z.of_N (lin3e15_ucls.ub (dcl d0))<=3 /\ 0<=lin3e15_cross.uD (dcl d0)<=1000)%Z) by (vm_compute;repeat split;discriminate).
 apply lin3e678_scale.scale_at. unfold lin3e678_range.startBand. rewrite lin3s7_blk.LpN_S.
 pose proof (pow4_L (P0-1)) as G. replace (S (P0-1)) with P0 in G by (clear - B;lia).
 pose proof (lin3e38_lvk.p4_lin P0 ltac:(clear - B;lia)) as Pl.
 pose proof Band as Bd.
 revert X1 X2 Af Tf Hu G Pl B Bd. generalize x0 (tollL P0) (APz P0) (4^Z.of_nat P0)%Z (LpN (P0-1)) (lin3e15_ucls.ub (dcl d0)) (lin3e15_cross.uD (dcl d0)) P0.
 clear. intros. lia.
Qed.
Local Notation A0 := (lin3x11_debok.gapA P0 x0).
Local Notation Y0 := (Z.to_N (Z.of_N H0-4*(tollL P0-x0)-12)).
Theorem lean_debris : lin3x29_debris.leanOK P0 A0 Y0 /\ lin3e105_skel.rN Y0=3 /\
 forall ws X,lin3x10_leanroot.leanB n m ws X=lin3x29_debris.leanRear P0 A0 Y0 (lin3f27_fold.rowsRuns ws X).
Proof.
 pose proof class_x as (X1 & X2). pose proof refund_three as (Hb & Hm). pose proof big_p as B.
 pose proof (lin3e717_paid.toll_digit ka (PeanoNat.Nat.lt_le_incl _ _ K)) as T4.
 assert (X4:(x0 mod 4=3)%Z) by (apply lin3e725_tag.plain_digit;[exact pl0|rewrite mark_c;clear;lia]).
 pose proof (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia)) as Rg. change (lin3e38_sz.RegSz P0) in Rg.
 pose proof (lin3h78_wide.ap_form _ Rg) as Af. pose proof (lin3h78_wide.toll_form _ Rg) as Tf.
 pose proof (lin3e38_lvk.p4_lin P0 ltac:(clear - B;lia)) as Pl.
 assert (E4:p4 P0=(4^Z.of_nat P0)%Z) by apply p4_eq.
 assert (Mo:(256*p4 P0<=p4 (Pnx P0))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by (clear;lia). apply Z.pow_le_mono_r;[clear;lia|unfold Pnx;clear;lia]. }
 assert (Yv:Z.of_N Y0=(Z.of_N H0-4*(tollL P0-x0)-12)%Z).
 { apply Z2N.id. revert X1 X2 Hb Af Tf Pl E4 Mo B. generalize x0 (tollL P0) (APz P0) (Z.of_N H0) (p4 (Pnx P0)) (p4 P0) (4^Z.of_nat P0)%Z P0. clear. intros. lia. }
 assert (Av:Z.of_N A0=(3*(tollL P0-x0)+12)%Z).
 { unfold lin3x11_debok.gapA. apply Z2N.id. clear - X2. lia. }
 split;[|split].
 - unfold lin3x29_debris.leanOK. split;[|rewrite Yv,Av;split].
   + apply (proj2 (lin3x11_debok.rN3 _)). rewrite Av. clear - T4 X4. revert T4 X4. generalize (tollL P0) x0. intros. lia.
   + revert X1 X2 Af Tf Pl E4 Mo B. generalize x0 (tollL P0) (APz P0) (p4 (Pnx P0)) (p4 P0) (4^Z.of_nat P0)%Z P0. clear. intros. lia.
   + revert X1 X2 Hb Af Tf Pl E4 Mo B. generalize x0 (tollL P0) (APz P0) (Z.of_N H0) (p4 (Pnx P0)) (p4 P0) (4^Z.of_nat P0)%Z P0. clear. intros. lia.
 - apply (proj2 (lin3x11_debok.rN3 _)). rewrite Yv. clear - T4 X4 Hm. revert T4 X4 Hm. generalize (tollL P0) x0 (Z.of_N H0). intros. lia.
 - intros ws X. pose proof (lin3x10_leanroot.lean_shape n m ws X (proj1 (proj2 (proj2 LR)))) as E. cbv zeta in E. rewrite E,lean_fall. clear E.
   change (dP d0) with P0. unfold lin3e766_lean.slotChild,lin3e108_l1.leanRuns,lin3e108_l1.leanGs.
   replace (P0-(P0-1)-1) with 0 by (clear - B;lia). unfold lin3x29_debris.leanRear,lin3x11_debok.gapA.
   change (map (fun b=>(b-2)%N) (rev (lin3e24_law.frB (P0-1) 0))) with (@nil N). cbn [List.app trailRuns runsA].
   replace (Z.to_N (3*(tollL P0-x0)+14)-2)%N with (Z.to_N (3*(tollL P0-x0)+12)) by (clear - X2;lia).
   replace (N.of_nat (6*lin3k_phi.Lp (P0-1))) with (lin3e525_tick.sixGap (P0-1)) by (unfold lin3e525_tick.sixGap;pose proof (lin3e57_fun.LpF_nat (P0-1));lia).
   reflexivity.
Qed.
End Lean.
End lin3x29_guard.

Module lin3xt2_layers.
(* the prices of the root row from date S C on, marker C/2 kept, up to any last date Q whose first marker is still visible.
   Twin of lin3xe4_layers.miss_layers (odd C); at an even date the marker before the contact is paid because the contact is under the toll. *)
Import lin3e9_unit lin3e714_train lin3e718_law lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero
 lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e663_rate lin3e720_land lin3f16_older.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Lemma even_mark C : C mod 2=0 -> markerAt 2 C=C/2 /\ S C/2=C/2 /\ 2*(C/2)=C.
Proof.
 intro E. pose proof (Nat.div_mod C 2 ltac:(lia)) as D. rewrite E in D.
 assert (S C/2=C/2) by (symmetry;apply (Nat.div_unique (S C) 2 (C/2) 1);lia).
 unfold markerAt. rewrite Nat.add_1_r. lia.
Qed.
Lemma even_prices k : let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> C mod 2=0 -> (AP (upperP k)<valueAt d r C (C/2)<lin3e227_upper.tollL (upperP k))%Z -> forall j,j<C/2 -> (valueAt d r C j<=AP (dP d))%Z.
Proof.
 intros C d r K Ev (X1 & X2) j Hj. change (dP d) with (upperP k).
 destruct (bottom_ready k K) as [V A]. fold d in V. pose proof V as (D & _ & Cap & _). destruct (even_mark C Ev) as (_ & _ & E2).
 pose proof (proj1 (proj2 V)) as Rg. change (dP d) with (upperP k) in Rg.
 pose proof (lin3x10_mergeroot.toll_three (upperP k) Rg) as T3. pose proof (lin3h98_mass.ap_low (upperP k) Rg) as Al.
 assert (A0:(0<=AP (upperP k))%Z).
 { pose proof (lin3e38_sz.A_big _ Rg). lia. }
 assert (T:(3*valueAt d r C (C/2-1)<=valueAt d r C (S (C/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D| | |lia|].
   - exact (proj1 (proj2 A)).
   - vm_compute. discriminate.
   - replace (S (C/2-1)) with (C/2) by lia. lia. }
 replace (S (C/2-1)) with (C/2) in T by lia.
 pose proof (mark_order d r C j C (C/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.
Theorem even_layers k Q :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> S C<Q -> 0<wideMarker d r Q -> C mod 2=0 -> (AP (upperP k)<valueAt d r C (C/2)<lin3e227_upper.tollL (upperP k))%Z ->
 lin3v13_scan.guardsV d r (S C) (markerAt 2 C) (S (Q-S C)).
Proof.
 intros C d r K Sq Lm Ev XA.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (lin3xt2_site.next_any k C K F) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (bottom_ready k K) as [V A]. fold d r in V.
 destruct (even_mark C Ev) as (Mh & _ & E2).
 assert (Pos:forall a,a<=Q-S C -> 0<wideMarker d r (S C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (S C+a) 0 (Q-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (S C+a+(Q-(S C+a))) with Q in I by lia. lia. }
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. apply lin3e725_tag.tags_before;[exact (lin3i49_form.plain_root k K)|lia|].
     intros j Hj. rewrite Mh in Hj. exact (even_prices k K Ev XA j Hj).
   + rewrite Nat.add_succ_r. exact (previous_valid k (S C+a) K).
 - destruct a as [|a];cbn [savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Ready 0) as (_ & Fit & _). cbn [savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S C)) (markerAt 2 C)) as [Lt|Ge];[left;exact Lt|right].
     split;[lia|exact Y].
   + left. left. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
End lin3xt2_layers.

Module lin3xt2_even.
(* The root part.
   evenBand k : AP < contact <= 10.66 X  (X = 4^P; the toll is 10.667 X)
   even_law   : from the level's root arrival to the stop site, the lean rear under the root row (RootLawG)
   even_walk  : the register walks the root row and the lean rear, front FV (C = 0 mod 4) or F1 (C = 2 mod 4), at one or two visits of the stop (WalkG)
   so evenR is a root part of the product in lin3xt2_prod. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick
 lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3xt2_walk.leanRearG
 lin3e786_switch.secondOut lin3e716_rear.fall upperP lin3e735_fee.middleFee lin3e288_reserve.save.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Definition evenBand k : Prop := lin3xt2_root.missE k /\ (100*contact k<=1066*4^Z.of_nat (upperP k))%Z.
(* what the contact leaves under the root row, over any rows X *)
Definition leanB k (X:list run) : list run := let P:=upperP k in let '(_,G,a,b):=slots k (rootDate k) in
 trailRuns [sixGap P] (lin3xt2_walk.leanRearG P (contact k) G (lin3e716_rear.fall (low k) (contact k)) a b X).
Definition evenFront k : lin3f27_link.front := match snd (slots k (rootDate k)) with None => FV | Some _ => F1 end.
Definition evenR k : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (leanB k) (evenFront k).
(* the middle fee is far above KR + toll *)
Lemma middle_big P v : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P v -> (KR P+tollL P<=Z.of_N (lin3e735_fee.middleFee P v))%Z.
Proof.
 intros R (B & _ & _). pose proof (proj1 R) as H. pose proof (lin3e722_cap.og_full P R) as O. cbv zeta in O. pose proof (lin3e38_sz.A_big _ H) as A.
 pose proof (lin3e38_sz.KR_R _ H) as K1. pose proof (lin3e38_sz.UK_R _ H) as U1. pose proof (lin3e38_sz.L_A _ H) as L1.
Local Transparent lin3e735_fee.middleFee tollL.
unfold tollL. unfold lin3e735_fee.middleFee. rewrite Z2N.id by nia. nia.
Qed.
Local Opaque lin3e735_fee.middleFee tollL.
Lemma scale_big P : 976<=P -> (1000*4^Z.of_nat P<=lin3e93_sweep.p4 (Pnx P))%Z.
Proof.
 intro B. rewrite lin3e93_sweep.p4_eq. replace (Z.of_nat (Pnx P)) with (5+(Z.of_nat P+(3*Z.of_nat P+3)))%Z by (unfold Pnx;lia).
 rewrite !Z.pow_add_r by lia. change (4^5)%Z with 1024%Z.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (3*Z.of_nat P+3) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma slot_even k : 6<=k -> rootDate k mod 2=0 -> exists m G b,slots k (rootDate k)=(m,G,None,b) /\ (KR (upperP k)+tollL (upperP k)<=Z.of_N G)%Z /\
 (Z.of_N G<=64*lin3e93_sweep.p4 (Pnx (upperP k)))%Z /\ lin3xt2_read.wordOK (upperP k) G b.
Proof.
 intros K Ev. set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F. pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 pose proof (lin3v15_root.root_slots_any k C K F L12) as Bg. pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e42_fast.RegA (upperP k)) in RA.
 pose proof (proj1 RA) as Rg. pose proof (lin3xe3_root.big_up k K) as Big. pose proof (scale_big _ Big) as Sb.
 destruct (lin3xt2_root.even_four C Ev) as [M|M].
 - pose proof (lin3i20_kinds.slots_zero k C L12 M) as E. cbv zeta in E. rewrite E in Bg|-*. do 3 eexists. split;[reflexivity|].
   cbn [lin3i42_link.botOKG lin3xt2_read.wordOK] in *. destruct Bg as ((R1 & T1) & _). destruct R1 as (A1 & A2).
   split;[|split;[exact A2|exact T1]].
   pose proof (lin3e38_sz.KR_R _ Rg). pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg). pose proof (lin3e38_sz.A_big _ Rg).
Local Transparent tollL.
unfold tollL. lia.
 - pose proof (lin3i09_slots.slots_two k C L12 M) as E. cbv zeta in E.
   set (u:=S (lin3e668_law.finalCall C)) in E. set (v:=lin3e551_gap.launch u) in E.
   assert (V:v+2=C).
   { unfold v,u,lin3e551_gap.launch,lin3e668_law.finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
     pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
   rewrite E in Bg|-*. do 3 eexists. split;[reflexivity|].
   cbn [lin3i42_link.botOKG lin3xt2_read.wordOK] in *. destruct Bg as (_ & _ & ((_ & A2) & T1) & Pb & Ch & Rb).
   split;[|split;[pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k)));lia|exact (conj T1 (conj Pb (conj Ch Rb)))]].
   apply (middle_big _ _ RA). 
   change (lin3e257_gate.scaleR (low k) (lin3e504_hist.due k v)) with (lin3e27_geo.lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(lin3e504_hist.due_step k v ltac:(clear - K;lia)).
   assert (M1:S (mk2 v)=mk2 (S v)).
   { unfold v,lin3e551_gap.launch,lin3e259_index.markerAt. rewrite !Nat.sub_diag,!Nat.add_0_l.
     pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
     pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(clear;lia)). lia. }
   rewrite M1. exact (lin3e722_price.earlier k C (S v) K F ltac:(clear - C L12 V v;lia) ltac:(clear - C V v;lia)).
Qed.
Local Transparent lin3e716_rear.fall.
Lemma band_nums k : 6<=k -> rootDate k mod 2=0 -> evenBand k -> let P:=upperP k in let x:=contact k in let K:=lin3e716_rear.fall (low k) x in
 976<=P /\ (3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z /\ 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z /\ (4^Z.of_nat P<=KR P)%Z.
Proof.
 intros K7 Ev (Pr & Hi) P x K. pose proof (root_date k K7) as F. pose proof (lin3xe3_root.big_up k K7) as Big. split;[exact Big|].
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_sz.RegSz P) in Rg.
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as A1. pose proof (lin3e38_sz.AP_R _ Rg) as A2.
 pose proof (lin3e38_sz.n_A _ Rg) as N1. unfold lin3xt2_root.missE in Pr. fold P x in Pr.
 split;[unfold tollL in *;lia|].
 destruct (lin3xt2_root.even_half _ Ev) as (E1 & _).
 pose proof (lin3x05_one.root_large k K7) as L12. pose proof (lin3e669_origin.bottom_age k _ K7 F) as Age.
 assert (Res:(x mod lin3e9_inv.mZ (dh (low k))=dc (low k))%Z).
 { unfold x,lin3x05_guard.contact. rewrite E1. pose proof (Nat.Div0.mul_div_le (rootDate k) 2) as HD. rewrite lin3e669_origin.bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S (rootDate k)) (rootDate k/2) ltac:(clear - K7;lia) ltac:(clear - HD L12;lia)) ltac:(clear - Age HD;lia)). }
 destruct (proj2 (lin3e695_drop.aligned_drop (low k) x (lin3e695_base.root_lined k K7) Res Pr)) as (B1 & B2 & _).
 split;[exact B1|]. split;[exact B2|]. clear - A1 K1 L1 N1 P x;lia.
Qed.
Local Opaque lin3e716_rear.fall.
Theorem even_walk n0 z mm : let k:=level (S n0) in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k+3<=lastTurn k -> rootDate k mod 2=0 -> evenBand k ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (evenR k).
Proof.
 intros k Kz P64 BigC Late Ev Bd V. assert (K:6<=k) by (clear - Kz;lia).
 set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=low k). set (r:=seed k). set (P:=upperP k).
 pose proof (root_date k K) as F. fold C in F. pose proof (lin3w23_marker.last_marker k K P64) as Mq. fold q d r in Mq.
 change (mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q))) in V.
 destruct (lin3xt2_layers.even_mark C Ev) as (Mh & _ & E2).
 assert (Mm:S q<=mm<=S (S q)) by (destruct V as [->|(-> & _)];lia).
 assert (Pm:0<wideMarker d r (mm-1)).
 { destruct V as [->|(-> & J)];[replace (S q-1) with q by lia;exact Mq|replace (S (S q)-1) with (S q) by lia;exact J]. }
 unfold lin3xt2_prod.WalkG,evenR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xt2_prod.gF]. fold k. fold C q d r P.
 split;[lia|]. split;[lia|]. exists (mm-S C). split;[lia|]. split;[lia|].
 intros fr y s Nf Lo Hi Fs. unfold lin3xt2_prod.walkB in *. cbn [lin3xt2_prod.gU] in *. fold k in Hi|-*. fold P C in Hi|-*.
 pose proof (proj1 Bd) as Pr. unfold lin3xt2_root.missE,lin3x05_guard.contact in Pr. fold C in Pr. rewrite Mh in Pr.
 pose proof (lin3xt2_layers.even_layers k (mm-1) K ltac:(fold C;lia) Pm Ev Pr) as Gd. fold C d r in Gd. replace (S (mm-1-S C)) with (mm-S C) in Gd by (clear - BigC C Kz Late V d k q r;lia).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 remember (mm-S C) as t eqn:Et. destruct t as [|a];[exfalso;clear - Et Late Mm;lia|].
 set (sc:=lin3e716_iter.savedCount d r (S C) (mk2 C) (S a)) in *.
 change (dP d) with P in *.
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3e727_six.funding 9 fb P (y+sc) 3 s) by (unfold fb,lin3h97_link.frontS in *;destruct fr;[exact Fs|exact Fs|congruence]).
 assert (HP:P<=Pnx P) by (unfold Pnx;clear;lia).
 pose proof (lin3xe3_root.big_up k K) as BP. fold P in BP.
 destruct (lin3v13_scan.rewind_v d r (S C) (lin3i09_trail.root_row_ok k (S C) K ltac:(fold C;(clear - BigC C k;lia))) 9%Z (S C) (mk2 C) (S a) ltac:(clear;lia) (le_n _) Gd fb (y+sc) s ltac:(clear - BP C Et HP Lo P d k r sc;lia)
   ltac:(change (dP d) with P;fold sc;clear - Hi Mh E2;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with P in M1,Sz. fold sc in Sz.
 destruct (band_nums k K Ev Bd) as (_ & N2 & N3 & N4 & N5). fold P in N2,N3,N4,N5.
 destruct (slot_even k K Ev) as (m & G & b & Es & G1 & G2 & Wd). fold C in Es. fold P in G1,G2,Wd.
 assert (Ar:lin3xt2_read.arrives P 9 y1 e1).
 { unfold lin3xt2_read.arrives. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S C) (mk2 C))%bool;cbn [lin3v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (lin3xt2_read.read_even P (lin3e716_rear.fall d (contact k)) (contact k) BP N2 (proj2 Bd) N3 N4 G N5 G1 G2 9 b y1 e1 ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) Wd
   ltac:(clear - Sz Lo;lia) ltac:(clear - Sz Hi Mh E2;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 assert (Gr:lin3xt2_read.growE P b<=3*P+9) by (unfold lin3xt2_read.growE;destruct b;(clear - BP P V d k q r;lia)).
 do 3 eexists. exists (y1+lin3xt2_read.growE P b).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[unfold evenFront;fold C;rewrite Es;cbn [snd];unfold lin3xt2_read.frontE in M2;destruct b;exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Mh E2;lia|]. split;[clear - Sz;lia|].
 intro X. rewrite D1. unfold leanB. cbv zeta. fold C. rewrite Es. rewrite D2. reflexivity.
Qed.
End lin3xt2_even.

Module lin3ya6_even.
(* The missing root at an even date over any rows: B, what lies under the root, is a variable, row two at 0 mod 4 included. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e573_order
 lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_fields
 lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3e664_prefix lin3e558_quiet lin3e108_end lin3e672_budget lin3e659_bound lin3e716_rear
 lin3e669_origin lin3e551_read lin3xt2_root.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3xt2_walk.leanRearG secondOut lin3e540_touch.atDate.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation contact := lin3x05_guard.contact.
Theorem even_left n B c : let k:=level n in
 6<=k -> rootDate k mod 2=0 -> missE k -> lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ lin3xt2_site.leftAt n (lin3xt2_even.leanB k B) dst.
Proof.
 intros k K Ev Pr (Arr & Rear & _). set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=low k) in *. set (r:=seed k) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (slots_none k C L12 Ev) as (m1 & G1 & b1 & S1). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G1 a b1.
 destruct (bottom_ready k K) as [V Rap]. fold d r in V,Rap.
 destruct Fields as (_ & Stock & _). fold d r m in Stock.
 destruct (stock_room d r _ G b V Stock) as [Min Room].
 destruct (even_half C Ev) as [E1 E2]. fold m in E1.
 assert (Ex:contact k=valueAt d r C m) by reflexivity.
 pose proof (lin3xe3_root.big_up k K) as Big. change (upperP k) with P in Big,Pr,At. unfold missE in Pr. change (upperP k) with P in Pr. rewrite Ex in Pr.
 set (h:=C/2) in *. rewrite E1 in Pr,I,At.
 pose proof (bottom_age k C K F) as Age.
 assert (UH:h<=C) by (unfold h;pose proof (Nat.Div0.mul_div_le C 2);lia).
 destruct (lin3e664_prefix.usable d r C V) as (Mw & Next & Bounds).
 assert (Eq:wideMarker d r C=h).
 { destruct (lt_dec (wideMarker d r C) h) as [J|J];[|unfold h in *;lia].
   pose proof (proj1 (lin3e695_edge.first_iff d r C V Rap) (or_introl J)) as W.
   change (tollL P<=valueAt d r C h)%Z in W. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:lin3e594_pass.paidSteps d r C h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - refine (lin3e669_align.bottom_land k C C i K F (le_n _) _ (Bounds i J)). unfold markerAt,h in *. pose proof (Nat.Div0.div_le_mono C (C+1) 2 ltac:(lia)). lia. }
 assert (Res:(valueAt d r C h mod lin3e9_inv.mZ (dh d)=dc d)%Z).
 { pose proof (Nat.Div0.mul_div_le C 2) as HD. unfold d,r. rewrite bottom_price by lia. exact (proj2 (lin3e504_class.marker_class k (S C) h ltac:(lia) ltac:(unfold h;lia)) ltac:(unfold h;lia)). }
 pose proof (proj2 (lin3e695_drop.aligned_drop d _ (lin3e695_base.root_lined k K) Res Pr)) as Dr.
 pose proof (lin3xt2_walk.slot_leanG d r C h _ G None b T V Min ltac:(revert Room;unfold P;clear;intro;lia) UH I Paid Pr Dr) as Up.
 fold P in Up. pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. rewrite Cash in Up.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) T C _ c _ _ (root_room' n C K F) At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xt2_site.leftAt. fold k C d r m. rewrite E1.
 eexists. eexists. split;[exact End|]. split;[exact Next|].
 unfold lin3xt2_even.leanB. cbv zeta. fold C. rewrite S2. change (upperP k) with P. rewrite Ex,E1,<-Out. unfold afterLean,fall. cbn [runsZ runsA runsB]. fold d P. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
Theorem even_law n B c : let k:=level n in 6<=k -> rootDate k mod 2=0 -> missE k -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3xt2_site.leanRearR k (lin3xt2_even.leanB k B)) dst.
Proof.
 intros k K Ev Pr At. destruct (even_left n B c K Ev Pr At) as (mid & R1 & L). destruct (lin3xt2_site.left_site n _ mid K L) as (dst & R2 & S2).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
End lin3ya6_even.

Module lin3xv9_layers.
(* The prices of the root row from date S C on behind an odd root whose contact is past AP, up to any last date Q whose first marker is still visible.
   lin3xe4_layers.miss_layers is the case Q = lastTurn, lin3xt2_layers.even_layers the even date. A second visit needs Q = S (lastTurn). *)
Import lin3e9_unit lin3e714_train lin3e718_law lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero
 lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e663_rate lin3e720_land lin3f16_older.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Theorem odd_layers k Q :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> S C<Q -> 0<wideMarker d r Q -> C mod 2=1 -> (valueAt d r C (C/2)<=AP (dP d))%Z ->
 lin3v13_scan.guardsV d r (S C) (markerAt 2 C) (S (Q-S C)).
Proof.
 intros C d r K Sq Lm Ev XA.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (lin3xt2_site.next_any k C K F) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (bottom_ready k K) as [V A]. fold d r in V.
 assert (Mh:markerAt 2 C=C/2+1).
 { unfold markerAt. symmetry. apply (Nat.div_unique (C+1) 2 (C/2+1) 0);[lia|]. pose proof (Nat.div_mod_eq C 2). lia. }
 pose proof (Nat.div_mod_eq C 2) as Hc. rewrite Ev in Hc.
 assert (Pos:forall a,a<=Q-S C -> 0<wideMarker d r (S C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (S C+a) 0 (Q-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (S C+a+(Q-(S C+a))) with Q in I by lia. lia. }
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. apply lin3e725_tag.tags_before;[exact (lin3i49_form.plain_root k K)|lia|].
     intros j Hj. change (lin3e259_index.markerAt 2 C) with (markerAt 2 C) in Hj. rewrite Mh in Hj. pose proof V as (D & _ & Cap & _).
     exact (Z.le_trans _ _ _ (mark_order d r C j C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) XA).
   + rewrite Nat.add_succ_r. exact (previous_valid k (S C+a) K).
 - destruct a as [|a];cbn [savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Ready 0) as (_ & Fit & _). cbn [savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S C)) (markerAt 2 C)) as [Lt|Ge];[left;exact Lt|right].
     split;[lia|exact Y].
   + left. left. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
End lin3xv9_layers.
