(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land
 e259_to_i38_budget e309_factors_to_numbers e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e409_to_h50_bridge e445_to_i49_final e477_to_f03_head
 e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e549_to_i12_two e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e674_to_i47_put
 e687_to_x04_spent e74_to_e196_spill e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj exv_to_exv_rows f17_to_h93_rows i02_to_v14_face i04_to_w08_occ
 i04_to_x47_face i12_to_w12_guards.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w12_level.
Import lin3e565_seed lin3e766_roll lin3e41_tow lin3e221_loop lin3e671_law lin3e223_place lin3e83_law lin3f10_guard lin3e696_law lin3e38_lvl
 lin3e668_law lin3e20_zone lin3e756_wide lin3e584_row lin3e786_switch lin3e786_test lin3f27_link lin3e659_bound lin3e572_real lin3e768_choose
 lin3e765_back lin3e653_site lin3e653_find lin3e653_start lin3e565_tail lin3i04_ten lin3w11_rows lin3w11_tests.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice
 lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg limitAt fourthAge safeT zeroT highT.
Definition cutT k j (U M X:Z) : bool :=
 (safeT k j (U-1) X && highT k j U (U/2) X && highT k j U (U/2-2) X && zeroT k j (M-1) X && (9<=?U) && (U<?M))%Z.
Lemma cut_facts k j u m U M X : 6<=k -> pK k=X -> Z.of_nat u=U -> Z.of_nat m=M -> cutT k j U M X=true ->
 exists h, u=S h /\ safeN k j h /\ highN k j (S h) (S h/2) /\ highN k j (S h) (S h/2-2) /\ S h/2-2+2<=S h/2 /\ zeroN k j (m-1) /\ 9<=u /\ u<m.
Proof.
 intros K EX EU EM T. unfold cutT in T. repeat rewrite Bool.andb_true_iff in T. destruct T as (((((T1 & T2) & T3) & T4) & T5) & T6).
 apply Z.leb_le in T5. apply Z.ltb_lt in T6. destruct u as [|h];[exfalso;lia|]. exists h.
 assert (H4:4<=S h/2) by (apply Nat.div_le_lower_bound;lia).
 assert (Hu:S h/2<=S h) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 split;[reflexivity|]. split;[exact (safe_test k j h (U-1)%Z X K EX ltac:(lia) T1)|].
 split;[exact (high_test k j (S h) (S h/2) U (U/2)%Z X K EX EU E2 Hu T2)|].
 split;[exact (high_test k j (S h) (S h/2-2) U (U/2-2)%Z X K EX EU ltac:(rewrite <-E2;lia) ltac:(lia) T3)|].
 split;[lia|]. split;[exact (zero_test k j (m-1) (M-1)%Z X K EX ltac:(lia) T4)|]. lia.
Qed.
Definition slotOf (U:Z) : nat := Z.to_nat ((U-9) mod 4).
Lemma slot_at u U : Z.of_nat u=U -> 9<=u -> slotOf U<=3 /\ u=thirdDate (thirdLength u)+slotOf U.
Proof.
 intros <- N. unfold slotOf,thirdDate,thirdLength.
 pose proof (Z.mod_pos_bound (Z.of_nat u-9) 4 ltac:(lia)) as B. pose proof (Z.div_mod (Z.of_nat u-9) 4 ltac:(lia)) as D.
 assert (E:Z.of_nat ((u-9)/4)=((Z.of_nat u-9)/4)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 revert B D E. generalize ((Z.of_nat u-9) mod 4)%Z,((Z.of_nat u-9)/4)%Z,((u-9)/4). intros a b c. lia.
Qed.
Definition isF1 (f:lin3f27_link.front) : bool := match f with F1=>true | _=>false end.
End lin3w12_level.

Module lin3w14_rootg.
Import lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin
 lin3e9_unit lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg lin3e695_law.
Local Open Scope Z_scope.
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3i04_start.N1 lin3i04_start.N2 cL20 lin3e38_fin.M2K lin3h15_e504_hist.due upperP
 vL capital lowD.
Lemma ap_mass k : (7<=k)%nat -> vL lam2 (kap2K k) (AP (upperP k))<8*lam2*root_power k.
Proof.
 intro K. pose proof (kap_tiny k (PeanoNat.Nat.lt_le_incl _ _ K)) as A. rewrite limit_form in A.
 pose proof (kap_nn k (PeanoNat.Nat.lt_le_incl _ _ K)) as B. pose proof (reg_row k (PeanoNat.Nat.lt_le_incl _ _ K)) as R.
 rewrite cap_form,(lin3h78_wide.ap_form _ R). pose proof (lin3e38_sz.A_big _ R) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 rewrite m2_form in A. rewrite rp_form.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 unfold lam2.
 revert A B D Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)).
 clear. intros. lia.
Qed.
Theorem over_ap k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 lam2*2^35*base_power k<=gainAt lam2 C m*(cL20*4096*Yq k 20 5) ->
 AP (upperP k)<valueAt (lowD k 3) (due k 0%nat) C m.
Proof.
 intros K P J H. destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V R]. destruct V as (D & _).
 assert (G0:0<=gainAt lam2 C m).
 { unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. }
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E.
 pose proof (ap_mass k K) as U. rewrite cap_form in U.
 destruct (sharp_start k ltac:(lia) P) as [S Er]. rewrite Er in U.
 assert (B:0<base_power k) by (rewrite bp_form;apply Z.pow_pos_nonneg;lia).
 assert (M:8*lam2*(2^32*base_power k^16)<=gainAt lam2 C m*startMass k).
 { clear E U Er. set (I:=gainAt lam2 C m) in *. clearbody I. set (m0:=startMass k) in *. clearbody m0.
   set (y:=cL20*4096*Yq k 20 5) in *. clearbody y. set (x:=base_power k) in *. clearbody x.
   assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
   apply (proj2 (Z.mul_le_mono_pos_r _ _ x B)).
   pose proof (Z.mul_le_mono_nonneg_r _ _ (x^15*x) (Z.lt_le_incl _ _ (Z.mul_pos_pos _ _ P15 B)) H) as H1.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G0 S) as S1.
   replace (I*(y*x^16)) with (I*y*(x^15*x)) in S1 by ring.
   replace (8*lam2*(2^32*x^16)*x) with (lam2*2^35*x*(x^15*x)) by ring.
   replace (I*m0*x) with (I*(m0*x)) by ring. lia. }
 revert E U M. generalize (gainAt lam2 C m*startMass k) (8*lam2*(2^32*base_power k^16)) (valueAt (lowD k 3) (due k 0%nat) C m) (AP (upperP k)) (kap2K k).
 clear. intros. lia.
Qed.
End lin3w14_rootg.
