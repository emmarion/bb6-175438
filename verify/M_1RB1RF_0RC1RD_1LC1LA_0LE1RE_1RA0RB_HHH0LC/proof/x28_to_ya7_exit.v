(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e105_to_e707_train e110_to_h08_path e115_to_e362_gate e17_to_f74_low e184_to_e227_upper
 e200_to_i39_walk e20_to_ex5_tie e213_to_e221_partial e227_to_e335_child e229_to_e549_four e232_to_e493_land e246_to_h10_exit e259_to_i38_budget
 e267_to_e581_range e272_to_h69_last e27_to_e28_merge e27_to_e38_up e308_factor_to_test e309_factors_to_numbers e30_to_e40_chk e343_to_e695_law
 e38_to_e579_speed e38_to_e772_index e395_to_e761_measure e39_to_w08_pow e424_to_e581_prices e445_to_i49_final e448_to_f23_slots e491_to_e706_join
 e499_to_e512_hit e516_to_e715_compare e610_to_h07_all e648_to_x93_return e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_e698_second
 e697_to_h22_four e702_to_xs8_enter e714_to_x04_gap e725_space_to_space e732_to_v12_mid e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill
 e774_to_xf2_cut e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor ex6u_to_xb1_scan ex6u_to_xt1_lscan ex6u_to_xw8_marg exv_to_exv_rows
 f17_to_h93_rows h92_to_x75_band h94_to_x28_fser i03_to_zf0_contact i04_to_w08_occ i42_to_xy3_slot i47_to_v14_pinchs m1_to_m2_reent v04_band_to_bsite
 v06_to_v06_dates v20_to_xm9_room w14_to_xf5_mark w22_to_xh1_guard x07_to_x28_ftrail x07_to_x29_debris xf3_to_yb1_edge1 xp0_to_xt6_three
 xs8_bal_to_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3x28_turn.
Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq lastTurnL.
Theorem line_two_fullN n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 75*(1021*y)<11*2^pK k -> 2^pK k<=160*(1021*y) -> lin3x28_full.twoFull n.
Proof.
 intros k Q y K FD Y A B. unfold lin3x28_full.twoFull. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split;[|]].
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+2) (2+S t)=1021^1*2^0*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^1*2^0) with 1021. split;[exact A|exact B].
Qed.
Local Transparent pK lin3e35_kap.P0K Yq lastTurnL.
End lin3x28_turn.

Module lin3y01g_num.
Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors
 lin3e547_product lin3e573_order lin3e697_power lin3e92_crossz lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow
 lin3w11_tests.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK P0K Yq startMass limitMass.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity, only parsing) : bool_scope.
Definition scaleZ (k:nat) : Z := 23*Z.of_N (lK k)+4.
Lemma scale_ok k : pK k=scaleZ k. Proof. exact (lin3e92_crossz.pK_l k). Qed.
Lemma base_form k : base_power k=2^scaleZ k. Proof. unfold base_power. rewrite scale_ok. reflexivity. Qed.
Lemma turns_at n h : (2*h+3<=lin3e137_cnt.cntA (S n) true)%nat ->
 (2*lin3h94_tail.turnsLeftO true (S n) h+2*h+1<=lin3e137_cnt.cntA (S n) true<=2*lin3h94_tail.turnsLeftO true (S n) h+2*h+2)%nat.
Proof.
 intro H. unfold lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO. revert H. generalize (lin3e137_cnt.cntA (S n) true). clear. intros c H.
 destruct (Nat.even c) eqn:E.
 - apply Nat.even_spec in E. destruct E as (a & ->). replace (2*a-2*h-2)%nat with ((a-h-1)*2)%nat by lia. rewrite Nat.div_mul by discriminate. lia.
 - assert (O:Nat.odd c=true) by (rewrite <-Nat.negb_even,E;reflexivity). apply Nat.odd_spec in O. destruct O as (a & ->).
   replace (2*a+1-2*h-1)%nat with ((a-h)*2)%nat by lia. rewrite Nat.div_mul by discriminate. lia.
Qed.
End lin3y01g_num.

Module lin3xb4_cap.
Import lin3e20_zone lin3e699_pin lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_k2 lin3e39_inst lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper
 lin3e257_measured lin3e555_order lin3e573_order lin3e669_origin lin3e93_sweep lin3i04_start lin3i20_start lin3e547_product lin3e309_factors
 lin3w13_rootg lin3e659_bound.
Local Open Scope Z_scope.
Local Opaque startMass limitMass root_power base_power kap2K pK lin3e9_unit.AP N1 N2 cL20 lin3e38_fin.M2K lin3h15_e504_hist.due upperP vL capital lowD
 tollL.
Local Notation dueL k := (@lin3h15_e504_hist.due true k 0%nat).
Lemma plain_rootL k : (7<=k)%nat -> lin3e725_tag.plainRow (lowD k 3) (dueL k).
Proof.
 intro K. destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 split;[exact V|]. split.
 - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2)%nat. unfold Pnx. lia.
 - intro x. change (dlam (lowD k 3)) with (lamT 0). change (dkap (lowD k 3)) with (kapT k 0).
   exact (lin3e735_plain.tier_residue k 0 (PeanoNat.Nat.lt_le_incl _ _ K) x).
Qed.
Theorem marker_zeroL k (Q:nat) : (7<=k)%nat ->
 tollL (upperP k)<=valueAt (lowD k 3) (dueL k) (S Q) 0 -> wideMarker (lowD k 3) (dueL k) (S Q)=0%nat.
Proof.
 intros K T. destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [_ R]. destruct R as (_ & _ & _ & _ & A & _).
 apply lin3x92_cap.marker_gone. rewrite dp_row in A|-*. lia.
Qed.
Definition fee_okL (e:Z) : bool := (lam2+256*16336)*lin3i04_start.N1<=?(256*16336)*(lin3i04_start.N2*(e*lam2))*lam2.
Lemma fee_constL : fee_okL 40960=true. Proof. vm_compute. reflexivity. Qed.
Lemma fee_algc c l y n1 n2 e g b : 0<c -> 0<l -> 0<=y -> 0<=n1 -> 0<=n2 -> 0<=e -> l<=g -> (l+c)*n1<=c*(n2*(e*l))*l -> e*(l*g*y)<=b -> (g+c)*y*n1<=c*(n2*b).
Proof.
 intros C L Y A B E G H T.
 assert (S1:c*n1*l<=c*n1*g) by (apply Z.mul_le_mono_nonneg_l;nia).
 assert (S2:l*((g+c)*n1)<=g*((l+c)*n1)) by nia.
 assert (S3:g*((l+c)*n1)<=g*(c*(n2*(e*l))*l)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S4:(g+c)*n1<=c*(n2*(e*l))*g).
 { apply (Z.mul_le_mono_pos_l _ _ l L). refine (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S3 _)). apply Z.eq_le_incl. ring. }
 refine (Z.le_trans _ (c*(n2*(e*(l*g*y))) ) _ _ _).
 - replace ((g+c)*y*n1) with (y*((g+c)*n1)) by ring. replace (c*(n2*(e*(l*g*y)))) with (y*(c*(n2*(e*l))*g)) by ring.
   apply Z.mul_le_mono_nonneg_l;assumption.
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Local Transparent tollL vL.
Theorem fee_capL k (Q:nat) : (7<=k)%nat -> 64<=pK k -> 40960*lin3e699_pin.measured k Q<=2^pK k ->
 valueAt (lowD k 3) (dueL k) (S Q) 0-tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K P B.
 assert (H:(1*gainAt lam2 (S Q) 0+256*16336)*Yq k 20 5*N1<=(256*16336)*(N2*base_power k)).
 { rewrite bp_form,Z.mul_1_l.
   unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   assert (L0:0<lam2) by (vm_compute;reflexivity).
   assert (Yp:0<Yq k 20 5) by exact (yq_pos k (PeanoNat.Nat.lt_le_incl _ _ K)).
   assert (G:lam2<=lam2^Z.of_nat (S Q)).
   { rewrite <-(Z.pow_1_r lam2) at 1. apply Z.pow_le_mono_r;[exact L0|lia]. }
   assert (E:lam2^Z.of_nat (Q+2)=lam2*lam2^Z.of_nat (S Q)).
   { replace (Z.of_nat (Q+2)) with (Z.succ (Z.of_nat (S Q))) by lia. apply Z.pow_succ_r. lia. }
   unfold lin3e699_pin.measured in B. rewrite E in B.
   apply (fee_algc (256*16336) lam2 (Yq k 20 5) N1 N2 40960 _ _ ltac:(lia) L0 (Z.lt_le_incl _ _ Yp) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) ltac:(discriminate) G).
   - apply Z.leb_le. exact fee_constL.
   - refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) B). ring. }
 pose proof (lin3w22_mid.part_mass k _ 1 (256*16336) (PeanoNat.Nat.lt_le_incl _ _ K) P (lin3w22_mid.gain_nn _ _) ltac:(lia) ltac:(lia) H) as M. rewrite Z.mul_1_l in M.
 pose proof (lin3h68_root.mass_scale true k ltac:(lia)) as ES. unfold lin3h68_root.seedFactor in ES. rewrite ES in M.
 assert (M2:gainAt lam2 (S Q) 0*lin3h68_root.startMassL true k<=256*limitMass k) by nia. clear M ES H.
 pose proof (lin3h98_mass.root_mass true k (S Q) 0 K (Nat.le_0_l _)) as E. rewrite <-E in M2. clear E.
 rename M2 into M. unfold lin3e27_geo.vL,lin3e27_geo.lam2 in M.
 pose proof (kap_tiny k (PeanoNat.Nat.lt_le_incl _ _ K)) as A. rewrite limit_form in A,M. pose proof (kap_nn k (PeanoNat.Nat.lt_le_incl _ _ K)) as Kn.
 pose proof (lin3w22_mid.upper_big k (PeanoNat.Nat.lt_le_incl _ _ K)) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 pose proof (reg_row k (PeanoNat.Nat.lt_le_incl _ _ K)) as Rg.
 assert (Tl:3*tollL (upperP k)=32*4^Z.of_nat (upperP k)-9*Z.of_nat (upperP k)-20).
 { unfold tollL. rewrite (lin3e38_sz.UK_R _ Rg). pose proof (lin3e38_sz.L_A _ Rg) as LA. lia. }
 rewrite p4_eq.
 revert A Kn M Dv Big Na Tl. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (dueL k) (S Q) 0) (tollL (upperP k)). clear. intros. lia.
Qed.
End lin3xb4_cap.

Module lin3xf3_num.
(* A date identity for the cut rows of the line. *)
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e259_index
 lin3e309_factors lin3e547_product lin3e573_order lin3e697_power lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3y01g_num.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq startMass limitMass.
Lemma Dt m : (2*(2*m+4+2)+3)%nat=lin3x03_mid.cutDate m 3. Proof. unfold lin3x03_mid.cutDate. lia. Qed.
End lin3xf3_num.

Module lin3xs8_lband.
(* Line route, the band 75/11 < R <= 160 of the full MergeFour merge: price, valuation, computed test over the line meter. *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3b2_rle lin3e35_kap lin3e221_loop lin3e223_place lin3e227_relay lin3h05_origin lin3e137_cnt
 lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Section Four.
Variable n : nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Definition fullLine : Prop := lin3xs8_full.mergeFull ka jj dd.
Definition fullPrice : Prop :=
 lin3e221_full.mergeOK ka jj dd /\ lin3e221_full.mergeOK ka (jj+2) (S dd) /\ lin3e221_blocks.enables ka (jj+4) (S dd) /\
 lin3e221_blocks.enables ka (jj+6) (S (S dd)) /\
 (75*Yq ka (jj+6) (2+S (S dd))<11*2^pK ka /\ 2^pK ka<=160*Yq ka (jj+6) (2+S (S dd)))%Z.
Lemma full_of_price : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> fullPrice -> fullLine.
Proof.
 intros K0 FD (A & B & C & D & Lo & Hi).
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+6) (S (S dd)) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K0;lia) _ _ V) as E.
 assert (P0:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 split;[|split;[exact V|]].
 - split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|]. intro M.
   pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+6) (S (S dd)) ltac:(clear - K0;lia) V) M) as P.
   unfold lin3e308_gate.amount in P. clear - P Hi P0. lia.
 - destruct (lin3v04_band.deficit_Y ka (jj+6) (2+S (S dd)) ltac:(clear - K0;lia) ltac:(clear;lia) E) as (z & Z0 & Uz & H3 & ->).
   rewrite Z0 in Lo.
   pose proof (proj1 (lin3e134_tok.A_big ka ltac:(clear - K0;lia))) as Ab.
   pose proof (lin3e134_tok.u_le ka ltac:(clear - K0;lia)) as Ul.
   apply (lin3xs8_band.full_arith (2^pK ka) (5*z+2)).
   + clear - Ab. lia.
   + clear - Uz. lia.
   + exact Lo.
   + rewrite H3. pose proof (Z.mul_nonneg_nonneg (2^pK ka) (5*z+2) ltac:(clear - P0;lia) ltac:(clear - Uz;lia)) as Q1.
     clear - Q1 Ul Uz P0. idtac. lia.
Qed.
End Four.
Import lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3h92_meter.
Local Open Scope Z_scope.
Theorem line_full_price n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 75*(266864896*y)<11*2^pK k -> 2^pK k<=160*(266864896*y) -> fullPrice n.
Proof.
 intros k Q y K FD Y A B. unfold fullPrice. fold k. fold Q. change (1021^2*256) with 266864896 in *.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & D1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split;[|split;[|split;[|split]]].
 - rewrite merge_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite merge_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite C1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite D1,U. clear - Y A. generalize dependent (2^pK k). intros. lia.
 - assert (Yf:Yq k (i+6) (2+S (S t))=1021^2*2^8*(Yq k 17 4*lam2^Z.of_nat (Q+2))).
   { rewrite Ei,Et. apply lin3w08_flag.yq_line;clear;lia. }
   rewrite Yf. fold (measuredL k Q). fold y. change (1021^2*2^8) with 266864896. split;[exact A|exact B].
Qed.
Local Open Scope bool_scope. Local Open Scope nat_scope.
End lin3xs8_lband.

Module lin3ya7_exit.
(* The line stop as one statement about the level, free of the root.
   lineExit n mm fr qe: from the refusal at the last turn, over any root whose dates are ready (readyAt: root date CR, first marker h) and over any word B behind the root row,
   the machine meets the root row at visit mm with front fr and register size qe.  Nothing in it names a root record, a root kind or the rows.
   exit_pass : a passF stop (CrossOne .. MergeTwo) : mm = S QL.
   latePass n : the stop's own part when the last visit comes one turn later;  late_full (the whole merge, 75/11 < R <= 160).
   exit_late : latePass, marker 0 still saved   : mm = S (S QL), qe = qeLift.
   exit_gone : latePass, marker 0 of the root row spent at S QL : mm = S QL, front FE, qe = qeLift + up + 3. *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e35_kap lin3e221_loop lin3h07_all lin3e93_sweep lin3e223_place lin3e227_relay lin3h05_origin
 lin3e137_cnt lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Opaque balanceAt.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation qeLift := lin3x07_four.qeLift.
Local Notation u4 n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))))).
(* the root's dates: it is seen from CR on, with first marker h, and can be kept at every later turn *)
Definition readyAt (n CR h:nat) : Prop :=
 lin3h05_origin.first_dateO true (level n)<=CR /\ (forall t,lin3e716_iter.canKeep (d0 n) (r0 n) (CR+t) (savedCount (d0 n) (r0 n) CR h t)) /\ CR<lastTurnL (level n).
Definition refusedAt (n CR h:nat) (B:list run) (FbN:N) (c:Q*tape) : Prop :=
 let QL:=lastTurnL (level n) in exists (T:list run) (post:list lev),
  lin3h07_young.freeAtT n FbN T QL post c /\ lin3e664_solid.intact (d0 n) (r0 n) QL (wideMarker (d0 n) (r0 n) (QL-1)) /\
  runsZ (dP (d0 n)) post T=trailRuns (passGaps (d0 n) (r0 n) QL (wideMarker (d0 n) (r0 n) (QL-1))) (rearAfter (d0 n) (r0 n) CR h (QL-CR) B).
Definition savedAt (n CR h mm:nat) : nat := savedCount (d0 n) (r0 n) CR h (mm-CR).
Definition rearAt (n CR h mm:nat) (B:list run) : list run := rearAfter (d0 n) (r0 n) CR h (mm-CR) B.
Definition lineExit (n mm:nat) (fr:lin3f27_link.front) (qe:nat) : Prop := forall CR h B,readyAt n CR h -> 2*(8*level n+64)<=CR ->
 0<savedAt n CR h mm -> lin3e725_tag.pricesFit (d0 n) (r0 n) mm (savedAt n CR h mm) -> 64<=qe -> qe+1+savedAt n CR h mm<=lin3e714_train.limit (upperP (level n)) ->
 forall FbN c,refusedAt n CR h B FbN c -> exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (wid n FbN) (S n) (lin3h97_link.frontS 9 (upperP (level n)) fr (qe+savedAt n CR h mm)) (den (rearAt n CR h mm B)) dst.
(* the stop's own part of a late ending: the register walks two root visits in one move *)
Definition latePass (n:nat) : Prop := let ka:=level n in let up:=upperP (level n) in let QL:=lastTurnL ka in
 forall (FbN:N) T1 post1 Y pre T2 post2 mid,lin3h05_origin.first_dateO true ka<=QL ->
 lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) mid -> runsZ up post1 T1=runsZ up pre Y ->
 lin3e672_lean.walks up (lin3h05_origin.atDateO true ka (S QL)) pre Y post2 T2 ->
 exists dst c',mid -[tm]->+ dst /\ 64<=qeLift n /\ lin3i44_pass.enteredM (wid n FbN) (S n) (Nat.even (u4 n)) (qeLift n) c' (runsZ up post2 T2) dst.
Section Stops.
Variable n : nat.
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 7<=ka.
Lemma big_up : 128<=up.
Proof. pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. Qed.
Section Root.
Variables (CR h:nat) (B:list run).
Hypothesis RR : readyAt n CR h.
Lemma saved_next i : CR<=i -> savedAt n CR h (S i)=wideMarker (d0 n) (r0 n) i.
Proof. intro L. unfold savedAt. replace (S i-CR) with (S (i-CR)) by (clear - L;lia). cbn [lin3e716_iter.savedCount]. f_equal. clear - L. lia. Qed.
Theorem shift_any (FbN:N) (c:Q*tape) : refusedAt n CR h B FbN c ->
 exists (T1:list run) (post1:list lev) (dst:Q*tape), c -[tm]->+ dst /\
  lin3e664_solid.intact (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL) /\
  runsZ (dP (d0 n)) post1 T1=trailRuns (passGaps (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL)) (rearAt n CR h (S QL) B) /\
  lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) dst.
Proof.
 intros (T & post & Far & I & W). pose proof (proj2 (proj2 RR)) as Late.
 pose proof (conj I W:lin3e716_rear.kept (d0 n) (r0 n) QL (wideMarker (d0 n) (r0 n) (QL-1)) T post _) as Kp.
 destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 pose proof (proj1 (proj2 RR) (QL-CR)) as Ck.
 assert (Lc:savedCount (d0 n) (r0 n) CR h (QL-CR)=wideMarker (d0 n) (r0 n) (QL-1)).
 { remember (QL-CR) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|]. cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia. }
 rewrite Lc in Ck. replace (CR+(QL-CR)) with QL in Ck by (clear - Late;lia).
 destruct Ck as (M & J & F & D & P).
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) P Kp M J F D)
   as (Y & pre & T1 & post1 & Eq & Act & [I1 W1]).
 rewrite (lin3i38_kept.rear_last (d0 n) (r0 n) CR h QL _ Late) in W1.
 pose proof (lin3x03_site.free_split n FbN T QL post c Y pre Far Eq) as Far1.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Far1.
 assert (FD:lin3h05_origin.first_dateO true ka<=QL).
 { exact (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) Late)). }
 destruct (lin3i39_tail.shift_first true n FbN Y QL pre c T1 post1 FD Far1 Act) as (dst & Run & Bs).
 exists T1,post1,dst. split;[exact Run|]. split;[exact I1|]. split;[exact W1|exact Bs].
Qed.
(* the visit after the last turn *)
Theorem walk_any (T1:list run) (post1:list lev) :
 lin3e664_solid.intact (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL) ->
 runsZ (dP (d0 n)) post1 T1=trailRuns (passGaps (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL)) (rearAt n CR h (S QL) B) ->
 exists Y pre T2 post2, runsZ up post1 T1=runsZ up pre Y /\
  lin3e672_lean.walks up (lin3h05_origin.atDateO true ka (S QL)) pre Y post2 T2 /\
  runsZ up post2 T2=trailRuns (passGaps (d0 n) (r0 n) (S (S QL)) (savedAt n CR h (S (S QL)))) (rearAt n CR h (S (S QL)) B).
Proof.
 intros I1 W1. pose proof (proj2 (proj2 RR)) as Late.
 pose proof (conj I1 W1:lin3e716_rear.kept (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL) T1 post1 _) as Kp.
 destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 pose proof (proj1 (proj2 RR) (S QL-CR)) as Ck.
 replace (CR+(S QL-CR)) with (S QL) in Ck by (clear - Late;lia).
 change (savedCount (d0 n) (r0 n) CR h (S QL-CR)) with (savedAt n CR h (S QL)) in Ck.
 rewrite (saved_next QL (Nat.lt_le_incl _ _ Late)) in Ck.
 destruct Ck as (M & J & F & D & P).
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) P Kp M J F D)
   as (Y & pre & T2 & post2 & Eq & Act & [_ W2]).
 rewrite (saved_next (S QL)) by (clear - Late;lia).
 unfold rearAt in W2.
 pose proof (lin3i38_kept.rear_last (d0 n) (r0 n) CR h (S QL) B ltac:(clear - Late;lia)) as RL.
 replace (S QL-1) with QL in RL by (clear;lia). rewrite RL in W2.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 exists Y,pre,T2,post2. split;[exact Eq|]. split;[exact Act|exact W2].
Qed.
End Root.
Theorem exit_pass fr0 qe : lin3x07_site.passF n (wid n) fr0 qe -> lineExit n (S QL) (lin3x03_tape.settle fr0) qe.
Proof.
 intros Pa CR h B RR _ Pos Pf Q0 Lm FbN c H.
 destruct (shift_any CR h B RR FbN c H) as (T1 & post1 & mid & Run1 & _ & W1 & Bs).
 unfold lin3e20_zone.denZ in Bs.
 destruct (Pa FbN (runsZ up post1 T1) mid Bs) as (mid2 & c' & Run2 & Cc & En).
 rewrite <-(saved_next CR h QL (Nat.lt_le_incl _ _ (proj2 (proj2 RR)))) in W1.
 destruct (lin3x03_tape.met_entered_frontF (wid n FbN) (S n) fr0 qe c' (d0 n) (r0 n) (S QL) (savedAt n CR h (S QL)) _ T1 post1 mid2
   eq_refl big_up Pf Cc Pos Q0
   ltac:(change (upperP (S (S n)+2)) with up;revert Lm;clear;destruct fr0;cbn [lin3x03_tape.slack];intros;lia) W1 En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|exact At].
Qed.
(* a late ending from the refusal to the second root visit *)
Lemma late_enter CR h B : latePass n -> readyAt n CR h -> forall FbN c,refusedAt n CR h B FbN c ->
 exists dst c',c -[tm]->+ dst /\ 64<=qeLift n /\ lin3i44_pass.enteredM (wid n FbN) (S n) (Nat.even (u4 n)) (qeLift n) c'
  (trailRuns (passGaps (d0 n) (r0 n) (S (S QL)) (savedAt n CR h (S (S QL)))) (rearAt n CR h (S (S QL)) B)) dst.
Proof.
 intros LP RR FbN c H. destruct (shift_any CR h B RR FbN c H) as (T1 & post1 & mid & Run1 & I1 & W1 & Bs).
 destruct (walk_any CR h B RR T1 post1 I1 W1) as (Y & pre & T2 & post2 & Eq & Act & W2).
 destruct (LP FbN T1 post1 Y pre T2 post2 mid (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) (proj2 (proj2 RR)))) Bs Eq Act) as (dst & c' & Run2 & Q64 & En).
 rewrite W2 in En. exists dst,c'. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact (conj Q64 En)].
Qed.
Theorem exit_late : latePass n -> lineExit n (S (S QL)) (lin3i39_rows.entryFront (Nat.even (u4 n))) (qeLift n).
Proof.
 intros LP CR h B RR _ Pos Pf Q0 Lm FbN c H. destruct (late_enter CR h B LP RR FbN c H) as (mid & c' & Run1 & _ & Et).
 destruct Pf as [Len Tg]. change (dP (d0 n)) with up in Tg.
 destruct (lin3i47_metfront.met_entered_any (wid n FbN) (S n) (Nat.even (u4 n)) (qeLift n) c' _ _ mid big_up Tg Q0
   ltac:(rewrite Len;change (upperP (S (S n)+2)) with up;clear - Lm;lia)
   ltac:(right;intro E0;rewrite E0 in Len;cbn [length] in Len;clear - Len Pos;lia) Et) as (dst & Run4 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run4)|]. rewrite Len in At. exact At.
Qed.
Lemma gaps_none d r u : passGaps d r u 0=nil. Proof. reflexivity. Qed.
Local Notation x0 := (lin3e573_order.valueAt (d0 n) (r0 n) (S QL) 0).
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate
 lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Theorem exit_gone : latePass n -> (lin3e227_upper.tollL up<=x0)%Z -> (x0-lin3e227_upper.tollL up<=64*p4 up)%Z -> lineExit n (S QL) lin3f27_link.FE (qeLift n+up+3).
Proof.
 intros LP Toll FeeC CR h B RR Big Pos Pf Q0 Lm FbN c H. destruct (late_enter CR h B LP RR FbN c H) as (mid & c' & Run1 & Q64 & Et).
 pose proof (proj2 (proj2 RR)) as Late. pose proof (lin3xb4_cap.marker_zeroL ka QL K Toll) as J0. pose proof (lin3xb4_cap.plain_rootL ka K) as Pl.
 set (z:=savedAt n CR h (S QL)) in *.
 destruct (lin3h95_scale.root_lean (d0 n) (r0 n) ka CR (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl eq_refl eq_refl Pl (proj2 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K))) Big) as (Cl & _).
 assert (Fee:lin3e717_paid.endBounds up (qeLift n+up+1) (Z.to_N (x0-lin3e227_upper.tollL up))).
 { refine (lin3x92_scan.zero_fee (d0 n) (r0 n) CR (S QL) _ Pl Cl ltac:(clear - Late;lia) ltac:(clear;lia) _ J0 Toll FeeC). change (dP (d0 n)) with up. clear - Lm. lia. }
 rewrite (saved_next CR h (S QL)),J0,gaps_none in Et by (clear - Late;lia).
 unfold lin3i44_pass.enteredM in Et. cbn [trailRuns] in Et.
 assert (Ez:rearAt n CR h (S (S QL)) B=lin3e716_rear.putRear (d0 n) (r0 n) (S QL) z (rearAt n CR h (S QL) B)).
 { unfold rearAt,z,savedAt. replace (S (S QL)-CR) with (S (S QL-CR)) by (clear - Late;lia).
   cbn [lin3e716_iter.rearAfter]. replace (CR+(S QL-CR)) with (S QL) by (clear - Late;lia). reflexivity. }
 rewrite Ez in Et. set (Rb:=rearAt n CR h (S QL) B) in *.
 assert (St:forall s,lin3i39_walk.entryR 9 (p4 (upperP (S (S n)+2))) (Nat.even (u4 n)) (qeLift n) c' s ->
   exists o len e,lin3i03_meter.StepM s o len e /\ lin3h97_link.frontS 9 up lin3f27_link.FE (qeLift n+up+3+z) e /\
    den (lin3e716_rear.putRear (d0 n) (r0 n) (S QL) z Rb) 0inf=o (den Rb 0inf)).
 { intros s Es.
   assert (F0:lin3e727_six.funding 9 (Nat.even (u4 n)) up (qeLift n) c' s).
   { unfold lin3e727_six.funding. unfold lin3i39_walk.entryR in Es. change (upperP (S (S n)+2)) with up in Es. destruct (Nat.even (u4 n));exact Es. }
   assert (Lz:qeLift n+dP (d0 n)+4+z<=lin3e714_train.limit (dP (d0 n))).
   { change (dP (d0 n)) with up. clear - Lm. lia. }
   destruct (lin3x92_scan.paid_zero (d0 n) (r0 n) 9 (Nat.even (u4 n)) (S QL) z (qeLift n) c' s ltac:(clear;lia) big_up J0 Pos Pf Q64 Lz Toll Fee F0)
     as (o0 & l0 & e0 & Run0 & M0 & D0).
   exists o0,l0,e0. split;[exact Run0|]. split.
   + change (dP (d0 n)) with up in M0. unfold lin3h97_link.frontS. unfold lin3e727_six.funding in M0. exact M0.
   + exact (D0 _). }
 destruct (lin3i03_meter.met_step _ _ _ _ _ _ mid St Et) as (dst & Run4 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run4)|exact At].
Qed.
(* the two bands whose register makes the late move *)
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate
 lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Section Bands.
Hypothesis Irr : ka mod 4=1.
Hypothesis K9 : 9<=ka.
Theorem late_full : lin3xs8_lband.fullLine n -> latePass n.
Proof.
 intro Bd. unfold latePass. cbv zeta. intros FbN T1 post1 Y pre T2 post2 mid FD Bs Eq Act.
 pose proof (lin3x07_four.turns_four n Irr K9) as U4. destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & Fit & _).
 unfold lin3e20_zone.denZ in Bs.
 destruct (lin3xs8_ftail.tail_fullO true n FbN QL (runsZ up post1 T1) Y T2 pre post2 mid FD Room2 Fit Bd Bs
   ltac:(unfold lin3e20_zone.denZ;rewrite Eq;reflexivity) Act) as (g & mid2 & Run2 & Pay & Cap & Tl).
 pose proof Bd as ((_ & _ & _ & En & NoPay) & Va & _).
 destruct (lin3x07_fser.series_liftO true n QL g FD Room2 En NoPay Va Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
 assert (N0:2*S (S (S (S (lin3h05_origin.pairsO true QL))))+4<=cntA (S n) true) by (clear - Room2;lia).
 destruct (lin3xs8_wroute.even_entered true n FbN _ _ _ g _ mid2 Ev Lc A4 ltac:(apply Nat.lt_0_succ) Ser Sm Xa N0 U4 Pay Cap Tl)
   as (mid3 & qe & c' & Run3 & Sz & Q64 & _ & Et).
 assert (Eq2:qe=qeLift n) by (unfold lin3x07_four.qeLift;clear - Sz;lia). rewrite Eq2 in Et,Q64.
 exists mid3,c'. split;[exact (progress_trans _ _ _ _ Run2 Run3)|exact (conj Q64 Et)].
Qed.
End Bands.
End Stops.
End lin3ya7_exit.
