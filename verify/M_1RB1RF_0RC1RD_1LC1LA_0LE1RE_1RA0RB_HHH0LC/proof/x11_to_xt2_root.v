(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie
 e221_to_e613_wide e224_to_e483_uniform e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e259_to_i38_budget e26_to_e485_digits e272_to_h69_last e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e30_to_e40_chk e313_to_e593_input
 e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final e448_to_f23_slots
 e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e557_to_e557_band e645_to_x17_dig e650_to_xv4_visit
 e652_to_i37_row e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_h22_four e736_to_x05_slot e74_to_e196_spill e766_to_xt2_walk
 e774_to_xf2_cut ex6_to_h24_blank h18_to_h32_touch h20_to_h30_restart i24_to_x05_three v07_to_xb8_zeron w22_to_xh1_guard x11_to_xx1_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x11_debok.
Import lin3e9_unit lin3e20_zone lin3e35_hcr lin3e35_cst lin3e227_upper lin3e525_tick lin3e105_skel lin3e93_sweep lin3x11_debris.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Definition gapA P x : N := Z.to_N (3*(tollL P-x)+12).
Lemma rN3 g : rN g=3 <-> (Z.of_N g mod 4=3)%Z.
Proof. unfold rN. pose proof (N2Z.inj_mod g 4) as E. change (Z.of_N 4) with 4%Z in E. pose proof (N.mod_upper_bound g 4 ltac:(lia)). split;intro Q0;lia. Qed.
End lin3x11_debok.

Module lin3xf3_amount.
(* The amounts on the line: what the lines above the root pay and hold at every root date (over_thirdL, over_amountL), for every level k >= 7. *)
Import List Znumtheory Zpow_facts lin3e38_k2 lin3h15_base lin3e41_tow lin3h17_e557_band lin3e42_fast lin3e255_tick lin3e288_class lin3e549_four
 lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field lin3e534_land lin3e41_fin lin3e39_inst lin3e530_ledger lin3e257_measured lin3e39_link
 lin3e38_fin lin3e259_index lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn
 lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds lin3h22_values lin3e230_cost lin3e288_reserve.
Local Open Scope nat_scope.
Local Opaque kap2K due lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation starting_at := (@lin3h17_e549_bounds.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Notation priced_cycle := (@lin3h20_admt.priced_cycle LINE_).
Local Notation core0_next := (@lin3h20_admt.core0_next LINE_).
Lemma pay_floorL ka C m : 7<=ka -> m<=C -> 2<=C -> (0<=exitPay ka C m)%Z.
Proof.
 intros K M L. destruct (lin3h70_root.bottom_readyL LINE_ ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _].
 rewrite <-(@lin3h15_e505_pay.mark_out LINE_ ka _ _ ltac:(lia)),<-(@lin3h70_root.bottom_priceL LINE_ ka _ _ ltac:(lia)).
 pose proof (lin3e669_align.floor_value _ _ C m V M) as X. pose proof (proj1 V) as (_ & _ & _ & LO & _). lia.
Qed.
Lemma over_cycleL ka u G :
 7<=ka -> rootLimit ka (4*S (S u)+2) -> rich (upperP ka) G -> cycleReady (lowD ka 3) (lin3h20_admt.core0 ka u) G.
Proof.
 intros K L T.
 split;[apply root_ok;lia|]. split;[exact (regA_PL ka 1 ltac:(lia))|].
 split;[apply (priced_cycle ka u (4*S (S u)+2) ltac:(lia));[lia|exact L]|].
 rewrite <-core0_next. split;[|exact T].
 destruct (markers_four (S (S u))) as (I & J & M & N).
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia) (4*S u+3) (2*S u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold payable4. cbv zeta.
 change (0<=reG lam2 (kap2K ka) (lin3h20_admt.core0 ka (S u)) /\ 0<=rbG lam2 (kap2K ka) (lin3h20_admt.core0 ka (S u))<=M2K ka /\
    0<=rcG lam2 (kap2K ka) (lin3h20_admt.core0 ka (S u)) /\ 0<=rdG lam2 (kap2K ka) (lin3h20_admt.core0 ka (S u)))%Z.
 unfold lin3h20_admt.core0. rewrite <-A,<-B,<-C,<-D. set (R:=4*S (S u)+2) in *.
 replace (S (4*S u+3)) with (4*S (S u)) by lia.
 split;[exact (proj1 (dated_bounds ka (4*S (S u)) R (S (2*S u+1)) ltac:(clear - K;lia) ltac:(unfold R;(clear;lia)) L ltac:(clear - I;lia)))|].
 replace (S (4*S (S u))) with (4*S (S u)+1) by lia.
 split;[exact (dated_bounds ka (4*S (S u)+1) R (S (S (2*S u+1))) ltac:(lia) ltac:(unfold R;lia) L ltac:(lia))|].
 replace (S (4*S (S u)+1)) with (4*S (S u)+2) by lia.
 split;[exact (proj1 (dated_bounds ka (4*S (S u)+2) R (S (S (2*S u+1))) ltac:(lia) ltac:(unfold R;lia) L ltac:(unfold R in *;lia)))|].
 unfold passAt. rewrite starting_at by lia.
 change (0<=exitPay ka (S (4*S (S u)+2)) (S (S (S (2*S u+1)))))%Z. apply pay_floorL;(clear - K;lia).
Qed.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged.
Lemma over_massL ka u : (7<=ka)%nat -> rootLimit ka (4*S (S u)+2) ->
 vL lam3 (kap3K ka) (amountAt ka u)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (lin3h20_admt.core0 ka u).
Proof.
 intros K L. assert (K6:(6<=ka)%nat) by lia.
 assert (E:amountAt ka u=toRow (lowD ka 3) (nextCore (lowD ka 3) (lin3h20_admt.core0 ka u)) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(core0_next ka u),<-(lin3h20_admt.refund_core ka u K6). exact (lin3h20_admt.amount_row ka (S u) (refund ka (2*u+2)) K6). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(lin3h20_admt.refund_core ka u K6). apply (refund_rich ka (2*u+2) K).
   exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+2) K6 ltac:(lia) L). }
 pose proof (over_cycleL ka u _ K L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e551_gap.restored_token (lowD ka 3) (lin3h20_admt.core0 ka u) R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Local Open Scope nat_scope.
Theorem over_thirdL ka u : 7<=ka -> rootLimit ka (4*S (S u)+2) ->
 (0<=thirdGap (upperP ka) (far ka (2*S u+2) (refund ka (2*u+2))))%Z.
Proof.
 intros K L. assert (K6:6<=ka) by lia.
 assert (R:rich (upperP ka) (refund ka (2*u+2))).
 { apply (refund_rich ka (2*u+2) K). exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+2) K6 ltac:(lia) L). }
 rewrite far_save.
 pose proof (@lin3h17_e557_band.actual_range LINE_ ka (2*(2*S u+2)) (2*S u+2) (4*S (S u)+2) K6 ltac:(lia) L
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A _].
 pose proof (@lin3h17_e557_band.actual_range LINE_ ka (2*(2*S u+2)+1) (S (2*S u+2)) (4*S (S u)+2) K6 ltac:(lia) L
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as [_ B].
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M. change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z in M.
 apply rich_gap;[exact (regA_PL ka 1 ltac:(lia))|exact R|exact A|lia].
Qed.
End Line.
Theorem over_amountL ka a b c u : 7<=ka -> @lin3h17_e546_gate.rootLimit true ka (4*S (S u)+2) ->
 lin3h18_touch.callAmount ka (2*u+4) (@lin3h17_e512_turn.refund true ka (2*u+4-2))=
 lin3e570_row.rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L.
 rewrite <-(lin3i37_inst.amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:@lin3h17_e546_gate.rootLimit true ka (4*S (S 0)+2)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@over_massL true ka u K L) as A. pose proof (@over_massL true ka 0 K L0) as A0.
 rewrite core_mass in A,A0 by (clear - K;lia).
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;(clear - H;lia)|].
 unfold lin3e570_row.rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lin3e39_inst.lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (lin3e39_inst.kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.
End lin3xf3_amount.

Module lin3xt2_root.
(* regular and child frame, C = 0 or 2 mod 4, any contact AP < x < toll.
   The visit is the plain lean (the slot gap is large: the normal gap at 0 mod 4, the middle fee at 2 mod 4), drop scale K = fall.
   Conclusion: the root row is left with the lean rear behind the marker C/2, read from date S C on (marker S C / 2 = C/2: at an even date the marker does not move). *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e573_order
 lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_fields
 lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3e664_prefix lin3e558_quiet lin3e108_end lin3e672_budget lin3e659_bound lin3e716_rear
 lin3e669_origin lin3e551_read.
Local Notation contact := lin3x05_guard.contact.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3xt2_walk.leanRearG secondOut lin3e540_touch.atDate.
Definition missE k : Prop := (AP (upperP k)<contact k<tollL (upperP k))%Z.
Lemma even_half C : C mod 2=0 -> markerAt 2 C=C/2 /\ S C/2=C/2.
Proof.
 intro E. unfold markerAt. rewrite Nat.add_1_r.
 assert (S C/2=C/2);[|split;assumption].
 pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite E in D.
 symmetry. apply (Nat.div_unique (S C) 2 (C/2) 1);[lia|]. lia.
Qed.
Lemma even_four C : C mod 2=0 -> C mod 4=0 \/ C mod 4=2.
Proof.
 intro O. pose proof (Nat.div_mod C 4 ltac:(lia)) as A. pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)) as B. lia.
Qed.
Lemma slots_none k C : 12<=C -> C mod 2=0 -> exists m G b,slots k C=(m,G,None,b).
Proof.
 intros L E. destruct (even_four C E) as [M|M].
 - do 3 eexists. exact (lin3i20_kinds.slots_zero k C L M).
 - do 3 eexists. exact (lin3i09_slots.slots_two k C L M).
Qed.
(* the stock of a slot with no fee gives a big slot gap (lin3e766_turn.spare_room, from the stock alone) *)
Lemma stock_room d r rs G b : viable d r -> stocked (dP d) (dM d) [lvOf (dP d) (rs,G,None,b)] ->
 (4096<=G)%N /\ (KR (dP d)+tollL (dP d)+4<=Z.of_N G)%Z.
Proof.
 intros V Stock. unfold stocked in Stock. rewrite lin3e551_read.visible_row in Stock. cbn [pocket lin3e34_tr.GI] in Stock.
 assert (K:1<=dP d) by (pose proof (proj1 (proj1 (proj2 V)));lia).
 pose proof (KR_UKg _ K). pose proof (AP_UKg _ K).
 pose proof (proj1 (two_landings _ (proj1 (proj2 V)))).
 assert (U:UKg (dP d)=tollL (dP d)) by exact (UKg_C _).
 pose proof (UKg_C (dP d)) as Un. destruct b;unfold lin3e34_tr.B0of in *;lia.
Qed.
End lin3xt2_root.
