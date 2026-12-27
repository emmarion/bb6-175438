(* 22 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial
 e222_to_e364_carry e227_to_e335_child e232_to_e493_land e252_to_e391_range e259_to_i38_budget e26_to_e485_digits e289_to_f80_f31_ten
 e308_factor_to_test e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law
 e38_to_e579_speed e38_to_e772_index e395_to_e761_measure e39_to_e365_tight e39_to_w08_pow e426_to_f44_endv e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e565_to_exv_law
 e56_to_e57_ev e585_to_e684_depth e586_to_e762_edge e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear
 e679_to_e695_base e687_to_x04_spent e697_to_e698_second e697_to_h22_four e702_to_xs8_enter e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo
 e725_space_to_space e72_to_e76_stop e734_to_i48_rear e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band
 e74_to_e196_spill e756_to_i22_rear e764_to_xy4_read e772_to_xu8_three e774_to_xf2_cut e775_law_to_law e775_to_xu2_fall e786_to_v10_fold
 e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life ex1_to_ya1_cond ex4_to_xf1_pass
 ex4_to_xt6_kid ex4_to_xv5_root ex7_to_ex7_pow ex7_to_xu3_back exd_to_xx0_root exv_to_exv_rows exv_to_yb1_paid exw_to_xz3_num f02_to_zq_fold
 f11_to_f80_f12_child f14_to_v04_gain f14_to_v07_marg f15_to_w59_price f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop f56_to_xe5_cut f78_to_f81_top
 i02_to_v14_face i03_to_zf0_contact i04_to_v06_grow i04_to_w08_occ i05_to_w59_pinchs i12_to_w12_guards i24_to_x05_three i47_to_v14_pinchs
 m1_to_m2_reent v04_band_to_bsite v08_to_xs8_ladmarg v14_to_v15_turn v15_to_x01_empty v16_foldg_to_modes v16_to_xt6_lser v18_to_w43_level
 v18_to_xf4_cut v19_to_w37_seed v20_to_xm9_room v21_cthree_to_cthree v23_to_x04_dec w12_to_w14_rootg w14_to_w14_head w14_to_x04_exits w14_to_xf5_mark
 w14_to_y03_kid w22_to_xh1_guard w24_to_xs9_two w26_to_xt4_ohead w27_to_xt0_tall w41_to_xt3_two w41_to_xt7_root w58_to_xs8_ladfold w60_to_xp0_stop
 w60_to_xu9_line x04_to_zg_exit x48_to_xt6_reg x75_to_xu5_line xd9_to_xv3_route xe0_to_xw6b_land xe2_to_xs4_rows xi2_to_xt2_prod xi2_to_xu0_walk
 xj2_to_xu6_route xm8_to_xu6_exit xp0_to_xt6_three xq3_to_ya4_car3 xs4_to_xs8_stop xs7_to_xw4_visit xs8_to_xx5_walk xt0_knum_to_knum xu9_to_xw6_site
 xw1_to_ya4_car1.
From L3 Require lin3xu5_stop lin3xx8_kfirst.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation rU := lin3xu0_row.rU.
Local Notation rD := lin3xu0_row.rD.
Local Notation rM := lin3xu0_row.rM.

Module lin3ex7_c_y03_gap.
Import lin3e27_geo lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e504_hist lin3e555_order lin3e671_law
 lin3e697_power lin3e573_order lin3e259_index lin3i04_start lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
Section WidthS.
Import lin3ex7_pow.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq.
Lemma gain_ev l u a b : Z.of_nat u=2*a+b -> 0<=a -> 0<=b -> lin3e555_order.gainAt l u (Z.to_nat a)=(muL l*l)^a*l^b.
Proof.
 intros U A B. unfold lin3e555_order.gainAt. replace (Z.of_nat (u-Z.to_nat a)) with (a+b) by lia. rewrite Z2Nat.id by exact A.
 rewrite Z.pow_mul_l,Z.pow_add_r by lia. ring.
Qed.
Lemma mark_next (u a:nat) : u=(2*a+1)%nat -> lin3e259_index.markerAt 2 (S u)=(a+1)%nat.
Proof. intros ->. rewrite lin3v15_empty.mk_even;replace (S (2*a+1))%nat with ((a+1)*2)%nat by lia;[apply Nat.div_mul|apply Nat.Div0.mod_mul];discriminate. Qed.
End WidthS.
End lin3ex7_c_y03_gap.

Module lin3xg0_rest.
(* the rest behind the short word for 4212 a <= 24000 Y <= 4590 a (a = 2^pK, Y = 1021*256*1021*measured k q; R = a/Y between 5.2288 and 5.6980):
   3 mod 4 and between 44 and 127 X^2. *)
Import Individual62 ES_v3 lin3b1_jump lin3e19_can Bool lin3e774_residue lin3e775_seed lin3e772_index lin3e775_bill lin3e775_walk lin3e17_law
 lin3e83_law List Arith Lia ZArith NArith lin3e35_kap lin3e38_sz lin3e38_lvk lin3e35_cst lin3e37_lean lin3e9_unit lin3e707_token lin3e722_gap
 lin3f14_gap lin3e222_guard lin3e222_pair lin3e92_inv lin3e92_crossz lin3e42_fast lin3e308_gate lin3e701_range lin3e93_sweep ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR lin3e570_row.rowIn.
Definition roomFour k q := let x:=1021*256*1021*lin3e699_pin.measured k q in 4212*2^pK k<=24000*x /\ 24000*x<=4590*2^pK k.
Lemma room_multiplier k q : roomFour k q -> lin3e699_pin.fourthBand k q.
Proof. unfold roomFour,lin3e699_pin.fourthBand. cbv zeta. pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)). lia. Qed.
Lemma room_date k q : (6<=k)%nat -> roomFour k q -> lin3e699_guard.lastTurn k=q.
Proof. intros K H. exact (lin3e699_pin.fourth_date k q K (room_multiplier _ _ H)). Qed.
Lemma room_stop k q : roomFour k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 intro H. pose proof (room_multiplier _ _ H) as [A B]. cbv zeta in A,B. unfold lin3e787_stop.chooseStop. cbv zeta.
 assert (0<lin3e699_pin.measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Theorem room_rest n q : (6<=lin3e221_loop.level n)%nat -> roomFour (lin3e221_loop.level n) q ->
 let P:=PK (lin3e221_loop.level n) in let g:=lin3w59_word.restOf n q in
 (g mod 4=3)%nat /\ 44*p4 (2*P)<=Z.of_nat g<=127*p4 (2*P).
Proof. intros K H. destruct (lin3w58_rest.band_rest n q 421200 459000 ltac:(lia) ltac:(lia) K ltac:(unfold roomFour in H;cbv zeta in H;lia)) as (M & B). split;[exact M|]. cbv zeta. lia. Qed.
Theorem room_collide n q : (6<=lin3e221_loop.level n)%nat -> roomFour (lin3e221_loop.level n) q -> lin3w59_word.collideAt n q.
Proof.
 intros K H G0 RP _. destruct (room_rest n q K H) as (M & B1 & B2). cbv zeta in B1,B2.
 assert (E:p4 (2*PK (lin3e221_loop.level n))=4^Z.of_nat (PK (lin3e221_loop.level n))*4^Z.of_nat (PK (lin3e221_loop.level n))) by (rewrite p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
 assert (Pp:0<4^Z.of_nat (PK (lin3e221_loop.level n))*4^Z.of_nat (PK (lin3e221_loop.level n))) by (apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;lia).
 rewrite E in B1,B2. apply lin3xg0_room.collide_from_room;[lia|exact M| |exact RP]. cbv zeta. clear - B1 B2 Pp. lia.
Qed.
(* The band for which the short word is known: the strip 4614..4631 of lin3w58_rest or the band roomFour. Both give the stop, the switch band and
   collideAt. *)
Definition gapFour k q := lin3w58_rest.tightFour k q \/ roomFour k q.
Theorem gap_facts n q : let k:=lin3e221_loop.level n in (6<=k)%nat -> gapFour k q ->
 lin3e699_guard.lastTurn k=q /\ lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour /\ lin3w59_read.switchBand k q /\ lin3w59_word.collideAt n q.
Proof.
 intros k K H.
 assert (P:0<2^pK k) by (apply Z.pow_pos_nonneg;[lia|unfold pK;lia]).
 assert (L:lin3e699_guard.lastTurn k=q) by (destruct H as [H|H];[exact (lin3w58_rest.tight_date k q K H)|exact (room_date k q K H)]).
 split;[exact L|]. split;[destruct H as [H|H];[exact (lin3w58_rest.tight_stop k q H)|exact (room_stop k q H)]|]. split.
 - rewrite <-L. apply (lin3w60_band.switch_band k K). rewrite L. unfold lin3w60_band.switchFour. cbv zeta.
   destruct H as [H|H];[unfold lin3w58_rest.tightFour in H|unfold roomFour in H];cbv zeta in H;clear - H P;lia.
 - destruct H as [H|H];[exact (lin3w59_bridge.collide_at n q (lin3w58_rest.tight_at n q K H))|exact (room_collide n q K H)].
Qed.
End lin3xg0_rest.

Module lin3xs8_grest.
(* the rest behind the short word for 4212 a <= 24000 Y <= 4631 a (a = 2^pK, Y = 1021*256*1021*measured k q; R = a/Y between 5.1825 and 5.6980):
   3 mod 4 and between 35 and 127 X^2. Contains lin3w58_rest.tightFour (4614..4631) and lin3xg0_rest.roomFour (4212..4590). *)
Import Individual62 ES_v3 lin3b1_jump lin3e19_can Bool lin3e774_residue lin3e775_seed lin3e772_index lin3e775_bill lin3e775_walk lin3e17_law
 lin3e83_law List Arith Lia ZArith NArith lin3e35_kap lin3e38_sz lin3e38_lvk lin3e35_cst lin3e37_lean lin3e9_unit lin3e707_token lin3e722_gap
 lin3f14_gap lin3e222_guard lin3e222_pair lin3e92_inv lin3e92_crossz lin3e42_fast lin3e308_gate lin3e701_range lin3e93_sweep ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR lin3e570_row.rowIn.
Definition shortBand k q := let x:=1021*256*1021*lin3e699_pin.measured k q in 4212*2^pK k<=24000*x /\ 24000*x<=4631*2^pK k.
Lemma short_multiplier k q : shortBand k q -> lin3e699_pin.fourthBand k q.
Proof. unfold shortBand,lin3e699_pin.fourthBand. cbv zeta. pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)). lia. Qed.
Lemma short_stop k q : shortBand k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 intro H. pose proof (short_multiplier _ _ H) as [A B]. cbv zeta in A,B. unfold lin3e787_stop.chooseStop. cbv zeta.
 assert (0<lin3e699_pin.measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
End lin3xs8_grest.

Module lin3xs8_kstop.
(* Child stop, full MergeFour merge (75/11 < R <= 160), marker 0 gone at S q, over a free root (childStopX) and an occupied root (childStopOX). The pass is lin3xs8_wroute.kid_entered. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap
 lin3e700_space lin3e91_chain lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3f02_site lin3e112_join
 lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3e716_rear
 lin3e715_saved lin3f16_older lin3f17_row lin3e93_sweep lin3v19_hbot lin3x04_pass lin3e37_lean lin3e96_ind lin3h96_series lin3e41_tow lin3e573_order.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation dP := lin3e41_tow.dP.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter lin3e653_start.horizonX lin3e786_fields.rootBottom
 lin3e786_switch.secondOut previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e573_order.valueAt lin3e227_upper.tollL.
Lemma site_free n U c : lin3e787_site.siteAt n U c -> lin3xs4_stop.siteR n (lin3e787_visit.lastRear (level n) U) c.
Proof. intros (_ & _ & S). exact S. Qed.
Lemma site_occ n U c : lin3x05_site.occSite n U c -> lin3xs4_stop.siteR n (lin3x05_site.occRear (level n) U) c.
Proof. intros (_ & S). exact S. Qed.
Section Child.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (due k 0).
Local Notation P := (upperP k).
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis W : lin3xs8_band.fullFour k q.
Hypothesis Ap : (lin3e9_unit.AP P<valueAt d r (S q) 0)%Z.
Hypothesis Rm : 2*(18+4*q)+12<=cntA (S n) false.
Hypothesis U4 : 4<=turnsLeft (S n) (tailPairs q).
Hypothesis Cq : C<q.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma K7c : 7<=k. Proof. clear - Ek. lia. Qed.
Lemma goneC : wideMarker d r (S q)=0.
Proof. apply lin3x92_cap.marker_gone. rewrite (lin3i08_join.root_scale k). exact Ap. Qed.
Lemma gapsC : previousGaps k (S q)=[].
Proof.
 destruct (lin3e715_saved.saved_gaps k (S q) (PeanoNat.Nat.lt_le_incl _ _ K7c)) as (Len & _). cbv zeta in Len. rewrite goneC in Len.
 destruct (previousGaps k (S q));[reflexivity|cbn in Len;clear - Len;lia].
Qed.
Theorem full_kid_site : lin3w37_stop.siteLawX n (lin3w37_stop.wideTail n).
Proof.
 intros U c Site. pose proof K7c as K7.
 destruct (lin3xe9_pass.last_rows k (PeanoNat.Nat.lt_le_incl _ _ K7) Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3xs8_stop.full_siteR n (lin3e787_visit.lastRear k U) c (PeanoNat.Nat.lt_le_incl _ _ K7) W Rm (site_free n U c Site) In Te M Fit Fo Di) as (mid & Run & Pay & At).
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3xs8_series.full_series n q (lin3e710_exact.externalGap k q) (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K7) W) Pay) as (_ & _ & _ & _ & _ & X & N).
 destruct (lin3f02_last.tail_child n (Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & Pg & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Pg)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold lin3w37_stop.wideTail. cbv zeta.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact (lin3xs8_band.fullcap k q ltac:(clear - K7;lia) (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K7) W))|reflexivity].
Qed.
(* the same over an occupied root *)

Theorem full_occ_site : lin3ex4_ostop.siteLawOX n (lin3ex4_ostop.occTail n).
Proof.
 intros U c Site. pose proof K7c as K7.
 destruct (lin3xe9_pass.last_rows k (PeanoNat.Nat.lt_le_incl _ _ K7) Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3xs8_stop.full_siteR n (lin3x05_site.occRear k U) c (PeanoNat.Nat.lt_le_incl _ _ K7) W Rm (site_occ n U c Site) In Te M Fit Fo Di) as (mid & Run & Pay & At).
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3xs8_series.full_series n q (lin3e710_exact.externalGap k q) (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K7) W) Pay) as (_ & _ & _ & _ & _ & X & N).
 destruct (lin3f02_last.tail_child n (Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & Pg & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Pg)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold lin3ex4_ostop.occTail. cbv zeta.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact (lin3xs8_band.fullcap k q ltac:(clear - K7;lia) (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K7) W))|reflexivity].
Qed.
Theorem child_rear u m base Fb g : (L6K k<=g)%N -> (Z.of_N g<=64*p4 P)%Z -> C<=u -> u<q -> m<=P0K k -> lin3e719_rewind.sweepable k u m (S (q-u)) ->
 exists e y obj len,
  lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ rowAt 19 P false y 3 e /\
  turnsLeft (S n) (18+4*q)*(PK k+3)+S (q-u)*(P+3)+(PK k+4)<=y /\
  y<=turnsLeft (S n) (18+4*q)*(PK k+3)+S (q-u)*(P+3)+(PK k+4)+3+2*P0K k /\
  incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n (tailPairs q))) (rearRuns n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) (wideMarker d r q) (rearAfter d r u m (S (q-u)) base)))) 0inf=obj (den base 0inf).
Proof.
 intros Pay Cap Root Lt Mb Sw. pose proof K7c as K7.
 destruct (lin3w37_stop.four_turns n Rm) as (E4 & Qs). rewrite E4.
 destruct (lin3xs8_series.full_series n q g (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K7) W) Pay) as (Ser & T1 & Sm & _ & A4 & Xa & N0).
 rewrite gapsC.
 destruct (lin3xs8_wroute.kid_entered n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns [] (putRear d r (S q) (wideMarker d r q) (rearAfter d r u m (S (q-u)) base))) Fb K7 K4 A4 Xa N0 Ser T1 U4 Sm Pay Cap)
   as (e0 & w & c & o1 & l1 & Run & Mg & Cc & Sz & I).
 set (v:=turnsLeft (S n) (tailPairs q)) in *. set (P1:=upperP k) in *. set (b:=lastSide false v) in *.
 pose proof (turns_small n (tailPairs q)) as U1. fold v in U1.
 destruct (lin3e707_token.large_scale k ltac:(clear - K7;lia)) as (Bg & _).
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7) P64) as Lq.
 destruct (lin3xe9_pass.last_rows k (PeanoNat.Nat.lt_le_incl _ _ K7) Cq) as (_ & _ & _ & _ & _ & Di).
 set (L:=wideMarker d r q) in *.
 pose proof (lin3v06_grow.wide_le d r q) as Oc. fold L in Oc.
 assert (Q2:q/2<=q) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P1=4*PK k+8) by (change P1 with (Pnx (PK k));unfold Pnx;clear;lia).
 assert (EL:limit P1=(4*P1+16)*(4*P1+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 assert (Tq:S (S (q-u))<=P0K k+1) by (clear - Lt Qs;lia).
 pose proof (Nat.mul_le_mono_r _ _ (P1+3) Tq) as M2. rewrite (Nat.mul_succ_l (S (q-u))) in M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P1+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P1+16)*(4*P1+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;clear;lia).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=v*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Tw:tailWait q=2*q+9) by (unfold lin3e705_gate.tailWait;clear;lia). rewrite Tw in Sz.
 assert (P128:128<=P1) by (rewrite EP,EK;clear - Bg;lia).
 assert (Lq2:L<=q) by (clear - Oc Q2;lia).
 pose proof (lin3i08_join.root_scale k) as Ed. fold P1 in Ed.
 pose proof (lin3xf5_mark.last_two k (PeanoNat.Nat.lt_le_incl _ _ K7) P64 ltac:(clear - Cq Big;lia)) as Lq1. fold L in Lq1.
 pose proof (lin3h95_scale.root_lean d r k C (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl eq_refl eq_refl (lin3i49_form.plain_root k (PeanoNat.Nat.lt_le_incl _ _ K7)) (proj2 (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K7))) Big) as Four.
 destruct Four as (Cl & _ & Mid0 & Lean0).
 pose proof (lin3xs8_fee.fee_cap6 k (PeanoNat.Nat.lt_le_incl _ _ K7) P64 ltac:(pose proof W as W1;unfold lin3xs8_band.fullFour in W1;cbv zeta in W1;clear - W1;lia)) as Fc.
 pose proof (lin3i49_form.plain_root k (PeanoNat.Nat.lt_le_incl _ _ K7)) as Pr.
 assert (Q64:64<=w) by (clear - Sz Mu4 EK Bg;destruct b;lia).
 assert (Lim:w+P1+4+L<=limit P1) by (rewrite EL,EP;clear -Sz M1 Lq2 Qs EK;destruct b;lia).
 assert (Fee:(tollL (dP d)<=valueAt d r (S q) 0)%Z -> lin3e717_paid.endBounds (dP d) (w+dP d+1) (Z.to_N (valueAt d r (S q) 0-tollL (dP d)))).
 { intro Toll0. apply (lin3x92_scan.zero_fee d r C (S q) _ Pr Cl ltac:(clear - Cq;lia) ltac:(clear;lia));[rewrite Ed;clear - Lim;lia|exact goneC|exact Toll0|rewrite Ed;exact Fc]. }
 assert (M19:rowAt 19 (dP d) b w c e0).
 { rewrite Ed. pose proof (big_price P1 P128) as Y64. unfold rowAt.
   destruct b;exact (lin3i06_rear.margin_mono 18 19 (p4 P1) _ _ _ _ _ ltac:((clear; lia)) ltac:(pose proof (four_pos P1);(clear - P1 Y64; lia)) Mg). }
 destruct (lin3xf5_read.gone_zeroL d r C 19 b (S q) L w c e0 ltac:(clear;lia) ltac:(rewrite Ed;exact P128) (lin3e695_base.root_lined k (PeanoNat.Nat.lt_le_incl _ _ K7)) Mid0 Lean0 ltac:(clear - Cq;lia) goneC Lq1
   (lin3e725_tag.emitted_tags d r q Pr) Di Q64 ltac:(rewrite Ed;exact Lim) ltac:(rewrite Ed;exact Ap) Fee M19) as (o2 & l2 & e1 & Run2 & Rw1 & I2).
 rewrite Ed in Rw1.
 assert (Es:savedCount d r u m (S (q-u))=L) by (cbn [savedCount];replace (u+(q-u)) with q by (clear - Lt;lia);reflexivity).
 destruct (lin3f80_f17_row.rewind_c 19 k u m (S (q-u)) ltac:(clear;lia) K7 Root Sw false (w+P1+3+L+(if b then 1 else 0)) e1
   ltac:(clear -Q64;lia)
   ltac:(rewrite Es;fold P1;rewrite EL;clear -Sz M1 M2 Mb Lq2 Qs EK EP;destruct b;lia) Rw1)
   as (o3 & l3 & e & y & Path & Rw & Y & I3).
 rewrite Es in Y. fold P1 in Rw,Y,I3.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact Rw|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz EP;destruct b;lia|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz Mb Qs EP;destruct b;lia|].
 rewrite I. cbn [trailRuns]. rewrite I2,I3. reflexivity.
Qed.
Theorem full_kid_stop : lin3e696_law.rootCase k C -> lin3f18_sweep.seedGap k -> lin3w37_stop.childStopX n (lin3w37_stop.wideTail n) (18+4*q) (PK k+4).
Proof.
 intros Choice Gap. unfold lin3w37_stop.childStopX. cbv zeta.
 intros U h a t g R Fb u m base Seed TD Pay. unfold lin3w37_stop.wideTail in TD. cbv zeta in TD.
 destruct TD as (-> & -> & -> & Cap & ->).
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K7c (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7c) P64) Choice Gap Seed) as (Root & Lt & Mb & Sw).
 split;[exact Root|]. split;[exact Lt|].
 unfold lin3e787_visit.lastRear. rewrite Seed. exact (child_rear u m base Fb g Pay Cap Root Lt Mb Sw).
Qed.
Theorem full_occ_stop : C mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3ex4_ostop.childStopOX n (lin3ex4_ostop.occTail n) (18+4*q) (PK k+4).
Proof.
 intros Odd Ca Gap. unfold lin3ex4_ostop.childStopOX. cbv zeta.
 intros U h a t g R Fb TD Pay. unfold lin3ex4_ostop.occTail in TD. cbv zeta in TD.
 destruct TD as (-> & -> & -> & Cap & ->). pose proof K7c as K7.
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7) P64) as Lq.
 destruct (lin3x05_child.occ_sweep k K7 Lq Odd Ca Gap) as (Lt & Mb & Sw).
 exact (child_rear (S C) (lin3e259_index.markerAt 2 (S C)) (lin3x05_one.occBottom k U) Fb g Pay Cap (Nat.le_succ_diag_r _) Lt Mb Sw).
Qed.
End Child.
End lin3xs8_kstop.

Module lin3xs8_sharp.
(* the rest behind the short word to one hundredth of X^2, constants as variables: with h = 2400000 Y / 2^pK (Y = 1021*256*1021*measured k q, R = 2400000/h):
   rest / X^2 = 1024 - 4 h / 1875 up to -4/1875 .. +16/1875. *)
Import lin3b1_jump lin3e19_can lin3e774_residue lin3e775_seed lin3e772_index lin3e775_bill lin3e775_walk lin3e17_law lin3e83_law lin3e35_kap
 lin3e38_sz lin3e38_lvk lin3e35_cst lin3e37_lean lin3e9_unit lin3e707_token lin3e722_gap lin3f14_gap lin3e222_guard lin3e222_pair lin3e92_inv
 lin3e92_crossz lin3e42_fast lin3e308_gate lin3e701_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR lin3e570_row.rowIn.
Definition hBand lo hi k q := let Y:=1021*256*1021*lin3e699_pin.measured k q in lo*2^pK k<=2400000*Y /\ 2400000*Y<=hi*2^pK k.
Lemma hband_short lo hi k q : 421200<=lo -> hi<=463100 -> hBand lo hi k q -> lin3xs8_grest.shortBand k q.
Proof.
 intros A B (H1 & H2). cbv zeta in H1,H2. unfold lin3xs8_grest.shortBand. cbv zeta. assert (P:0<=2^pK k) by (apply Z.pow_nonneg;lia).
 assert (E1:421200*2^pK k<=lo*2^pK k) by (apply Z.mul_le_mono_nonneg_r;lia). assert (E2:hi*2^pK k<=463100*2^pK k) by (apply Z.mul_le_mono_nonneg_r;lia). clear - H1 H2 E1 E2. lia.
Qed.
Theorem sharp_rest n q lo hi : 421200<=lo -> lo<=hi -> hi<=463100 -> (6<=lin3e221_loop.level n)%nat -> hBand lo hi (lin3e221_loop.level n) q ->
 let P:=PK (lin3e221_loop.level n) in let g:=lin3w59_word.restOf n q in
 (g mod 4=3)%nat /\ (1920000-4*hi-4)*p4 (2*P)<=1875*Z.of_nat g<=(1920000-4*lo+16)*p4 (2*P).
Proof. intros L0 _ L2 K H. exact (lin3w58_rest.band_rest n q lo hi L0 L2 K H). Qed.
End lin3xs8_sharp.

Module lin3xu5_kid.
(* The whole range R <= 5 of the stop CrossOne on the child: no premise on the head. *)
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3xt6_core lin3xt6_route.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation CrossOne := lin3e787_stop.CrossOne.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Lemma place_child n rear mid : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3f01_site.tailSite n q rear CrossOne mid ->
 exists dst,mid -[tm]->+ dst /\ lin3f02_site.childSite n q rear CrossOne dst.
Proof.
 intros k q K Four (h & a & t & g & R & Data & Pay & End).
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact P|]. exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Theorem site_law_one n : let k:=level n in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k (lastTurn k)=CrossOne -> lin3x04_site.siteLaw n CrossOne.
Proof.
 intros k K Four Cs U c Site. destruct (lin3xp1_stop.one_site n U c K Cs Site) as (mid & Run & Ts).
 destruct (place_child n _ mid K Four Ts) as (dst & P & F). exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|exact F].
Qed.
Theorem occ_law_one n : let k:=level n in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k (lastTurn k)=CrossOne -> lin3x05_child.siteLawO n CrossOne.
Proof.
 intros k K Four Cs U c Site. destruct (lin3xp1_stop.one_siteO n U c K Cs Site) as (mid & Run & Ts).
 destruct (place_child n _ mid K Four Ts) as (dst & P & F). exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|exact F].
Qed.
(* The child's exit for R <= 15/4 as an instance. *)
Import lin3xt6_three.
Theorem one_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3xu5_stop.oneLeanP k -> 4<=lin3e705_end.turnsLeft (S n) (18+4*q) ->
 lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 (Stop & Edge) U4. fold q in Stop,Edge. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 destruct (lin3xu5_reg.one_facts n rear h a t g R (PeanoNat.Nat.lt_le_incl _ _ K7) Stop Edge TD) as (Eh & _ & Et & HR & L). fold k q in Eh,Et,HR,L.
 specialize (L U4 (route_kid n K7 Ev Lc) Fb).
 change (kidLand n Fb h a t g R (lin3xt4_gap.gapP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q)) t) R) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 split;[exact Eh|]. rewrite <-Eh in Qe,U4.
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 set (u:=lin3e705_end.turnsLeft (S n) h) in *.
 assert (W:lin3xt4_gap.gapW (route_kid n K7 Ev Lc) u t=u*(PK k+3)+(PK k+4)+t-(if lin3e709_walk.lastSide false u then 0 else 1)).
 { unfold lin3xt4_gap.gapW,route_kid. cbn [rt_w rt_x rt_f]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k.
   cbn [lin3xt6_core.offX]. unfold lin3f11_walk.offM,lin3xt4_gap.endS,lin3e709_walk.lastSide. destruct (Nat.even u);cbn [xorb];clear;lia. }
 unfold lin3xt4_gap.gapP in Qe. rewrite W in Qe. cbn [rt_r rt_x rt_f route_kid] in Qe. fold k in Qe.
 exists e,(u*(PK k+3)+(PK k+4)+t-(if lin3e709_walk.lastSide false u then 0 else 1)),3,(if lin3e709_walk.lastSide false u then lin3x04_pass.XV else lin3x04_pass.XE),obj,len.
 split;[exact Step|]. split;[destruct (lin3e709_walk.lastSide false u);exact Qe|]. split;[left;reflexivity|].
 split;[|rewrite Eq,HR;reflexivity].
 rewrite Et. clear - Cs Room2 K7. destruct (lin3e709_walk.lastSide false u);lia.
Qed.
Theorem one_exit_whole n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossOne -> 4<=lin3e705_end.turnsLeft (S n) (18+4*q) ->
 lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 Stop U4.
 destruct (Z_lt_le_dec (15*lin3e699_pin.measured k q) (4*2^pK k)) as [Ed|Ed].
 - exact (one_exit_kid n K7 K4 (conj Stop Ed) U4).
 - exact (lin3x04_exits.one_exit n K7 K4 Stop (or_intror Ed) U4).
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis Cs : lin3e787_stop.chooseStop k q=CrossOne.
Lemma one_parts : 7<=k /\ PK k+4<=4*PK k+9 /\ 4<=lin3e705_end.turnsLeft (S n) (18+4*q) /\ lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3x04_stop.turns_any n z (18+4*q) Ek ltac:(clear;fold k q;lia)) as U18. cbv zeta in U18.
 split;[exact K|]. split;[generalize (PK k);clear;intros;lia|]. split;[exact U18|exact (one_exit_whole n K K4 Cs U18)].
Qed.
Theorem kid_one : rootCase k (rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n (18+4*q) (PK k+4).
Proof.
 intros RC Sg. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.One K)|].
 exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) CrossOne).
 split;[exact (site_law_one n K K4 Cs)|].
 exact (lin3w37_stop.stop_of_mode n CrossOne _ _ (lin3x04_stop.stop_of_exit n _ _ _ K Cb (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) RC Sg Ex U)).
Qed.
Theorem kid_one_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossOne /\ lin3w14_stop.childStopT n CrossOne (18+4*q) (PK k+4).
Proof.
 intro Fi. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (site_law_one n K K4 Cs)|]. exact (lin3w14_stop.stopT_of_exit n _ _ _ K Cb (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) Fi Ex U).
Qed.
Theorem kid_one_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3xs4_kid.KidStopO n (18+4*q) (PK k+4).
Proof.
 intros Odd Ca Og. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.One K)|].
 exact (lin3xs4_kid.ostop_of_mode n CrossOne _ _ (occ_law_one n K K4 Cs) (lin3x05_child.stop_of_exitO n _ _ _ K Cb (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) Odd Ca Og Ex U)).
Qed.
End Stop.
End lin3xu5_kid.

Module lin3xu6_stop.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_reg
 lin3xu6_exit lin3xu6_reg.
Local Open Scope nat_scope.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
(* The stops CrossTwo and CrossFour on pinch and fold, for every level. two_lean_fold, two_lean_pinch, four_lean_fold, four_lean_pinch: the head is lean,
   15/4 < R <= 60/13. two_all, four_all: the whole range up to 60/13 on either route. *)
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation sizeP := lin3ex4_pass.sizeP.
Section Four_parts.
Variables (n0 z:nat).
Let n := S n0.
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Lemma n4 : 3<=n. Proof. clear -Kz Z1. unfold k,level in Kz. lia. Qed.
Import lin3xt6_three lin3xu6_route.
Theorem two_lean_fold : k mod 4=3 -> twoLeanS k -> onePass n (mF n) lin3f27_link.FE (lin3v14_cross.qeCrossF n) /\ sizeP n z (mF n) lin3f27_link.FE (lin3v14_cross.qeCrossF n) (18+4*q+1).
Proof.
 intros M3 Tw. pose proof (lin3ex4_pass.cap_fold n0 z M3 n4) as Cap. fold n in Cap.
 assert (Sz:sizeP n z (mF n) lin3f27_link.FE (lin3v14_cross.qeCrossF n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (2*PK k+7) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra;cbv zeta;rewrite ?Nat.add_1_r;fold k q;clear;lia. }
 split;[|exact Sz].
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 pose proof (two_pass_reg n z (route_even false n Ev One) (wF n) (reg_fold n Ev One)) as P. cbv zeta in P. fold k q in P.
 replace (deadW (route_even false n Ev One) (turnsLeft (S n) (19+4*q)) (S (3+2*(q+2)))-1) with (lin3v14_cross.qeCrossF n) in P.
 { exact (P Kz Tw Sz). }
 unfold deadW,route_even,lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra,lin3h94_tail.tailSeedO. cbn [rt_w rt_x]. cbv zeta.
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,One. fold k q. replace (S (18+4*q)) with (19+4*q) by (clear;lia). clear. lia.
Qed.
Theorem two_lean_pinch : k mod 4=2 -> twoLeanS k -> onePass n (mP n) lin3f27_link.FE (lin3v14_cross.qeCrossP n) /\ sizeP n z (mP n) lin3f27_link.FE (lin3v14_cross.qeCrossP n) (18+4*q+1).
Proof.
 intros M2 Tw. pose proof (lin3ex4_pass.cap_pinch n0 z M2 n4) as Cap. fold n in Cap.
 pose proof (lin3ex4_pass.sweep_le n n4) as Sw. fold k in Sw.
 assert (Sz:sizeP n z (mP n) lin3f27_link.FE (lin3v14_cross.qeCrossP n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (lin3e456_mar.sweep_size (S n)+2*PK k+6) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v14_cross.qeCrossP;cbv zeta;rewrite ?Nat.add_1_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 split;[|exact Sz].
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 pose proof (two_pass_reg n z (route_odd n Ev Two) (wP n) (reg_pinch n Ev Two)) as P. cbv zeta in P. fold k q in P.
 replace (deadW (route_odd n Ev Two) (turnsLeft (S n) (19+4*q)) (S (3+2*(q+2)))-1) with (lin3v14_cross.qeCrossP n) in P.
 { exact (P Kz Tw Sz). }
 unfold deadW,route_odd,lin3v14_cross.qeCrossP,lin3h94_tail.tailSeedO. cbn [rt_w rt_x]. cbv zeta.
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q. replace (S (18+4*q)) with (19+4*q) by (clear;lia). clear. lia.
Qed.
Theorem four_lean_pinch : k mod 4=2 -> fourLeanS k -> onePass n (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) /\ sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3).
Proof.
 intros M2 Tw. pose proof (lin3ex4_pass.cap_pinch n0 z M2 n4) as Cap. fold n in Cap.
 pose proof (lin3ex4_pass.sweep_le n n4) as Sw. fold k in Sw.
 assert (Sz:sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 3 (lin3e456_mar.sweep_size (S n)+4*PK k+11) 9);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 split;[|exact Sz].
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 pose proof (four_pass_reg n z (route_odd n Ev Two) (wP n) (reg_pinch n Ev Two)) as P. cbv zeta in P. fold k q in P.
 replace (wordW (route_odd n Ev Two) (turnsLeft (S n) (21+4*q)) (S (S (3+2*(q+2))))) with (lin3v16_four.qeFourP n) in P.
 { exact (P Kz Tw Sz). }
 unfold wordW,route_odd,lin3v16_four.qeFourP,lin3v16_four.uFour,lin3h94_tail.tailSeedO. cbn [rt_w rt_x]. cbv zeta.
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q. replace (18+4*q+3) with (21+4*q) by (clear;lia). clear. lia.
Qed.
Theorem four_lean_fold : k mod 4=3 -> fourLeanS k -> onePass n (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) /\ sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3).
Proof.
 intros M3 Tw. pose proof (lin3ex4_pass.cap_fold n0 z M3 n4) as Cap. fold n in Cap.
 assert (Sz:sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 3 (4*PK k+12) 9);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;clear;lia. }
 split;[|exact Sz].
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 pose proof (four_pass_reg n z (route_even false n Ev One) (wF n) (reg_fold n Ev One)) as P. cbv zeta in P. fold k q in P.
 replace (wordW (route_even false n Ev One) (turnsLeft (S n) (21+4*q)) (S (S (3+2*(q+2))))) with (lin3v16_four.qeFourF n) in P.
 { exact (P Kz Tw Sz). }
 unfold wordW,route_even,lin3v16_four.qeFourF,lin3v16_four.uFour,lin3h94_tail.tailSeedO. cbn [rt_w rt_x]. cbv zeta.
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,One. fold k q. replace (18+4*q+3) with (21+4*q) by (clear;lia). clear. lia.
Qed.
End Four_parts.
(* The whole range up to R = 60/13: the lean law above 15/4, the ordinary one below. *)
Definition fourLeanP (k:nat) : Prop := let q:=lastTurn k in
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour /\ (13*2^lin3e83_law.pK k<=60*256*1021*1021*lin3e699_pin.measured k q)%Z.
Definition onePart n z : Prop := exists M fr qe h,onePass n M fr qe /\ sizeP n z M fr qe h.

(* The ordinary laws and the lean ones together. *)
Import lin3xt6_three lin3xu6_route.
Theorem two_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xm8_stop.twoLeanP k -> onePart n z.
Proof.
 intros n k Kz Z1 P64 Mk (Stop & Hi).
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Lo|Lo].
 - assert (Tw:twoLeanS k) by exact (conj Stop (conj Lo Hi)).
   destruct Mk as [M|M];[pose proof (two_lean_pinch n0 z Kz Z1 M Tw) as P|pose proof (two_lean_fold n0 z Kz Z1 M Tw) as P];do 4 eexists;exact P.
 - refine (lin3xs4_stop.stop_one n0 z lin3y03_num.Two Kz Z1 P64 _ _).
   + exact Mk.
   + exact (conj Stop (or_intror Lo)).
Qed.
Theorem four_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> fourLeanP k -> onePart n z.
Proof.
 intros n k Kz Z1 P64 Mk (Stop & Hi).
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Lo|Lo].
 - assert (Tw:fourLeanS k) by exact (conj Stop (conj Lo Hi)).
   destruct Mk as [M|M];[pose proof (four_lean_pinch n0 z Kz Z1 M Tw) as P|pose proof (four_lean_fold n0 z Kz Z1 M Tw) as P];do 4 eexists;exact P.
 - refine (lin3xs4_stop.stop_one n0 z lin3y03_num.Four Kz Z1 P64 _ _).
   + exact Mk.
   + refine (conj Stop (or_intror _)). fold n k. clear -Lo. lia.
Qed.
End lin3xu6_stop.

Module lin3xu6_branch.
(* CrossTwo and CrossFour on the child for the whole range R <= 60/13, over a free root (kid_two_all, kid_four_all) and over an occupied root
   (kid_two_allO, kid_four_allO). *)
(* The child, the whole range up to 60/13. *)
Import lin3r_rules lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation PK := lin3e35_kap.PK.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Lemma four_low (a y:Z) : (4*a<=15*256*1021*1021*y -> 4*a<=15*1021*256*1021*y)%Z.
Proof. lia. Qed.
Section WidthS.
Theorem kid_two_all n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xm8_stop.twoLeanP k ->
 lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3xs4_kid.KidStop n (lin3y03_kid.hhOf Two q) (lin3y03_kid.cbOf Two (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) RC Sg.
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3xu6_kid.kid_two_part n z Kz K4 Pk (conj Stop (conj Lo Hi)) RC Sg).
 - exact (lin3xs4_kid.stop_plain n z Two _ Kz K4 Pk eq_refl (conj Stop (or_intror Lo)) RC Sg).
Qed.
Theorem kid_two_allO n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xm8_stop.twoLeanP k ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n (lin3y03_kid.hhOf Two q) (lin3y03_kid.cbOf Two (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) Odd Ca Og.
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3xu6_kid.kid_two_partO n z Kz K4 Pk (conj Stop (conj Lo Hi)) Odd Ca Og).
 - exact (lin3xs4_kid.ostop_plain n z Two _ Kz K4 Pk eq_refl (conj Stop (or_intror Lo)) Odd Ca Og).
Qed.
Theorem kid_four_all n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xu6_stop.fourLeanP k ->
 lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3xs4_kid.KidStop n (lin3y03_kid.hhOf Four q) (lin3y03_kid.cbOf Four (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) RC Sg.
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3xu6_kid.kid_four_part n z Kz K4 Pk (conj Stop (conj Lo Hi)) RC Sg).
 - exact (lin3xs4_kid.stop_plain n z Four _ Kz K4 Pk eq_refl (conj Stop (or_intror (four_low _ _ Lo))) RC Sg).
Qed.
Theorem kid_four_allO n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xu6_stop.fourLeanP k ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n (lin3y03_kid.hhOf Four q) (lin3y03_kid.cbOf Four (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) Odd Ca Og.
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3xu6_kid.kid_four_partO n z Kz K4 Pk (conj Stop (conj Lo Hi)) Odd Ca Og).
 - exact (lin3xs4_kid.ostop_plain n z Four _ Kz K4 Pk eq_refl (conj Stop (or_intror (four_low _ _ Lo))) Odd Ca Og).
Qed.
End WidthS.
End lin3xu6_branch.

Module lin3xu9_kid.
(* The child (0 mod 4), stops MergeTwo and CrossTwo, the whole band dropTwo (352 < 15 A/X <= 511.17, any number of dropped markers), either parity of the last turn, no condition on the root's date mod 4:
   the route law lin3xu9_two.any_drops at route_kid.  Free, First and occupied roots. *)
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3xt6_core lin3xt6_route.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Definition dropTail n : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in
 h=20+4*q /\ a=lin3f01_enter.trailIndex k h /\ t=S (3+2*(q+2)) /\ lin3e707_token.broad k v /\
 exists vs g p rest Rt,R=lin3e20_zone.trailRuns (vs++[g]) Rt /\ lin3xu9_route.dropsRear k vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear).
Theorem drop_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3xu9_reg.dropTwo k q -> 4<=lin3e705_end.turnsLeft (S n) (20+4*q) ->
 lin3x48_gstop.trailExitG n (dropTail n) (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 B U4. unfold lin3x48_gstop.trailExitG. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold dropTail in TD. cbv zeta in TD. fold k q in TD. destruct TD as (-> & -> & -> & Bv & vs & g & p & rest & Rt & -> & Rear).
 split;[reflexivity|].
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 pose proof (proj1 (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7))) as L. fold k q in L.
 pose proof (lin3xu9_two.choice_stop k q (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl (lin3xu9_reg.drop_choice k (PeanoNat.Nat.lt_le_incl _ _ K7) B)) as Test.
 pose proof (lin3xu9_two.any_drops false n (route_kid n K7 Ev Lc) Fb q v vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];lia).
 rewrite Ej,Ed in T.
 change (S (S (lin3h05_origin.pairsO false q))) with (20+4*q) in T.
 specialize (T L Room2 Test U4 Pay Bv Rear).
 change (kidLand n Fb (20+4*q) (lin3f01_enter.trailIndex k (20+4*q)) (S (3+2*(q+2))) v (lin3e20_zone.trailRuns (vs++[g]) Rt)
   (lin3xu9_route.dropsP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (20+4*q)) (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in T.
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 set (u:=lin3e705_end.turnsLeft (S n) (20+4*q)) in *.
 assert (W:lin3xu9_route.dropsW (route_kid n K7 Ev Lc) u (S (3+2*(q+2)))=u*(PK k+3)+3*PK k+7+S (3+2*(q+2))+(if Nat.even u then 0 else 1)).
 { unfold lin3xu9_route.dropsW,route_kid. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO,lin3e709_walk.lastSide.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. destruct (Nat.even u);cbn [xorb];lia. }
 unfold lin3xu9_route.dropsP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Cs Room2. destruct (Nat.even u);lia.
Qed.
Theorem site_law_drops n rear c : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3xu9_reg.dropTwo k q -> lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,dropTail n rear h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros k q K Four B Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3xu9_two.any_site n rear c (PeanoNat.Nat.lt_le_incl _ _ K) (lin3xu9_reg.drop_choice k (PeanoNat.Nat.lt_le_incl _ _ K) B) Site) as (v & vs & g & p & rest & Rt & mid & Run & Pay & Bv & Rear & At).
 fold k q in Pay,Bv,Rear,At.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0.
 assert (Eh:S (S (18+4*q))=20+4*q) by (clear;lia). rewrite Eh in At.
 change (lin3h94_tail.trailIndexO k false (20+4*q)) with (lin3f01_enter.trailIndex k (20+4*q)) in At.
 assert (X:lin3e368_origin.firstIndex false (20+4*q)=lin3e36_res.i0K k+lin3f01_enter.trailIndex k (20+4*q)).
 { unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (20+4*q) _ (S (3+2*(q+2))) v _ mid E One X ltac:(lia) At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold dropTail. cbv zeta. fold k q. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact Bv|].
 exists vs. exists g. exists p. exists rest. exists Rt. split;[reflexivity|exact Rear].
Qed.
Lemma cb_small n : 3*PK (level n)+8<=4*PK (level n)+9.
Proof. generalize (PK (level n)). intro x. lia. Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis B : lin3xu9_reg.dropTwo k q.
Lemma drop_parts : 4<=lin3e705_end.turnsLeft (S n) (20+4*q) /\ lin3x48_gstop.trailExitG n (dropTail n) (20+4*q) (3*PK k+8).
Proof.
 assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20. cbv zeta in U20.
 split;[exact U20|exact (drop_exit_kid n K K4 B U20)].
Qed.
(* the site part alone, no condition on the root *)
Theorem kid_drop_site : lin3w37_stop.siteLawX n (fun U=>dropTail n (lin3e787_visit.lastRear k U)).
Proof. assert (K:7<=k) by (clear -Ek;lia). unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (site_law_drops n _ c K K4 B (lin3xs4_stop.site_ordinary n U0 c Site)). Qed.

(* First root, with no gap asked. *)
Theorem kid_drop_first : rootFirst k (rootDate k) -> lin3x48_gstop.childStopTG n (dropTail n) (20+4*q) (3*PK k+8).
Proof.
 intro Fi. assert (K:7<=k) by (clear -Ek;lia). destruct drop_parts as (U & Ex).
 exact (lin3x48_gstop.stopT_of_exitG n (dropTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) Fi Ex U).
Qed.
(* occupied root *)
Theorem kid_drop_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3ex4_ostop.siteLawOX n (fun U=>dropTail n (lin3x05_site.occRear k U)) /\ lin3ex4_ostop.childStopOX n (fun U=>dropTail n (lin3x05_site.occRear k U)) (20+4*q) (3*PK k+8).
Proof.
 intros Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). destruct drop_parts as (U & Ex).
 split.
 - unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (site_law_drops n _ c K K4 B (lin3xs4_stop.site_occupied n U0 c Site)).
 - exact (lin3ya5_kstop.occ_of_exit n (dropTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) Odd Ca Og (lin3ya5_kstop.exit_plain _ _ _ _ Ex) U).
Qed.
Import lin3xt6_three.
Theorem kid_drop : rootCase k (rootDate k) -> seedGap k ->
 lin3w37_stop.siteLawX n (fun U=>dropTail n (lin3e787_visit.lastRear k U)) /\ lin3w37_stop.childStopX n (fun U=>dropTail n (lin3e787_visit.lastRear k U)) (20+4*q) (3*PK k+8).
Proof.
 intros RC Sg. assert (K:7<=k) by (clear -Ek;lia). destruct drop_parts as (U & Ex).
 split.
 - exact kid_drop_site.
 - exact (lin3ya5_kstop.free_of_exit n (dropTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) RC Sg (lin3ya5_kstop.exit_plain _ _ _ _ Ex) U).
Qed.
End Stop.
End lin3xu9_kid.

Module lin3xu9_test.
(* The child's stops in the band dropTwo for each kind of root: free (drop_free), occupied (drop_occ), first (drop_first). *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3ya0_z_ex4_kid lin3xs4_kid.
Section WidthS.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Section Kid.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z) (B:lin3xu9_reg.dropTwo k q).
Theorem drop_free : rootCase k (rootDate k) -> seedGap k -> KidStop n (hhOf Three q) (cbOf Three (PK k)).
Proof. intros RC Sg. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. eexists. exact (lin3xu9_kid.kid_drop n z Ek K4 Pk B RC Sg). Qed.
Theorem drop_occ : rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf Three q) (cbOf Three (PK k)).
Proof. intros Od Ca Og. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. eexists. exact (lin3xu9_kid.kid_drop_occ n z Ek K4 Pk B Od Ca Og). Qed.
Theorem drop_first : rootFirst k (rootDate k) -> lin3xs9_kid.StopAny n (hhOf Three q) (cbOf Three (PK k)).
Proof.
 intro Fi. split;[exact (sizes_of n Three ltac:(clear -Ek;lia))|]. exists (fun U=>lin3xu9_kid.dropTail n (lin3e787_visit.lastRear k U)). split;[exact (lin3xu9_kid.kid_drop_site n z Ek K4 B)|].
 pose proof (lin3xu9_kid.kid_drop_first n z Ek K4 Pk B Fi) as Pass. unfold lin3xs9_part.stopAny. cbv zeta. intros U h a t g R Fb Td Pay. unfold lin3x48_gstop.childStopTG in Pass. cbv zeta in Pass.
 destruct (Pass U h a t g R Fb Td Pay) as (-> & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 split;[exact Lt|]. exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|]. split;[exact Low|]. split;[exact Up|exact I].
Qed.
End Kid.
End WidthS.
End lin3xu9_test.

Module lin3xv1_cover.
(* stop_cover: at every level k = z+7 with 64 <= pK k and k mod 4 = 2 or 3 (pinch and fold), either the stop is read by one of the laws up to here
   (StopAt), or the exact integers A = 2^pK k and y = measured k (lastTurn k) lie in one of the intervals named GAP_... below. Those intervals have their
   own laws: lin3ya5_stops.reg_stop combines them with this theorem and has no exception left.
   In the text R is A over the multiple of y that belongs to the stop: 1021 y at CrossTwo and MergeTwo, 256*1021^2 y at CrossFour and MergeFour. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e257_measured.
Local Open Scope nat_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK.
Section Gaps.
Variable k : nat.
(* CrossTwo, 60/13 < R < 19208/4091 (4.61538 .. 4.69519: the lean unit does not fit the six-gap, the cascade starts above); on the fold the late law 320320/69000 <= R <= 14/3 (4.64232 .. 4.66667) lies inside and is taken out *)
Local Notation A := (2^pK k)%Z.
Local Notation x := (1021*measured k (lastTurn k))%Z.
Local Notation w := (1021*256*1021*measured k (lastTurn k))%Z.
Definition GAP_two : Prop := (60*x<13*A /\ 4091*A<19208*x)%Z /\ (k mod 4=2 \/ (69000*A<320320*x)%Z \/ (14*x<3*A)%Z).
(* CrossFour, 60/13 < R <= 5 *)
Definition GAP_four : Prop := (60*w<13*A /\ A<=5*w)%Z.
(* MergeFour, 5 < R <= 75/11: fold, and pinch with k = 6 mod 8 (even turns) *)
Definition GAP_merge_four : Prop := k mod 8<>2 /\ (5*w<A /\ 11*A<=75*w)%Z.
(* MergeFour, pinch with k = 2 mod 8 (odd turns): 5 < R < 24000/4631;  24000/4212 < R <= 75/11 *)
Definition GAP_merge_four_odd : Prop := k mod 8=2 /\
 ((5*w<A /\ 4631*A<24000*w) \/ (24000*w<4212*A /\ 11*A<=75*w))%Z.
End Gaps.
(* MergeFour, pinch with k = 2 mod 8: the strip between the tight law (lin3w58_tight.tightB, the room for the short word at most 40 X^2 - 20 PK) and the room law (lin3xg0_room.collide_from_room, at least 44 X^2),
   stated in the quantity both laws read, rest = lin3w59_word.restOf n q, X = 4^PK.  It lies inside 24000/4614 < R < 24000/4590 (5.2016 .. 5.2288). *)
Definition GAP_rest (n:nat) : Prop := let k:=level n in let q:=lastTurn k in let P:=lin3e35_kap.PK k in let rest:=Z.of_nat (lin3w59_word.restOf n q) in
 k mod 8=2 /\ (4590*2^pK k<24000*(1021*256*1021*measured k q) /\ 24000*(1021*256*1021*measured k q)<4614*2^pK k)%Z /\
 (40*lin3e93_sweep.p4 (2*P)-20*Z.of_nat P<rest<44*lin3e93_sweep.p4 (2*P))%Z.
Lemma pow_pos k : (0<2^pK k)%Z.
Proof. exact (lin3xv1_date.pow_pos k). Qed.
Definition stops n z : Prop := exists M fr qe h,onePass n M fr qe /\ sizeP n z M fr qe h.
Lemma stops_ok n z : stops n z -> StopOK n z (S (lastTurn (level n))).
Proof. intros (M & fr & qe & h & P & Sz). exact (lin3xs4_more.ok_one n z M fr qe h P Sz). Qed.
(* what the machine's visit count is: S q, or S (S q) at a lifted stop whose marker 0 is still there one turn later *)
Definition markS (k:nat) : nat := lin3e659_bound.wideMarker (lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)).
Definition StopAt n z : Prop := let k:=level n in let q:=lastTurn k in
 StopOK n z (S q) \/ (0<markS k /\ lin3xs8_band.fullFour k q /\ StopOK n z (S (S q))).
(* the marker is there or its value is above AP: no strip between ok_full and ok_full_gone *)
Lemma mark_split k : 1<=lastTurn k -> 0<markS k \/
 (lin3e9_unit.AP (upperP k)<lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)) 0)%Z.
Proof.
 intro Q. destruct (Z_lt_le_dec (lin3e9_unit.AP (upperP k)) (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)) 0)) as [H|H];[right;exact H|left].
 unfold markS. apply lin3f68_mark.marker_pos;[|rewrite (lin3i08_join.root_scale k);exact H].
 apply Nat.div_str_pos. lia.
Qed.

(* Odd turns at the stop MergeFour: k = 2 mod 8. *)
Lemma gate_odd n z : level n=z+7 -> level n mod 8=2 -> Nat.even (lin3e705_end.turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n))))=false.
Proof.
 intros Kz M. pose proof (lin3xt4_reg.turns_odd n M ltac:(lia)) as O. pose proof (lin3w60_step.uS_four n z Kz) as U4. unfold lin3w60_step.uS in U4.
 assert (E:lin3v16_modes.uOne n=lin3e705_end.turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n)))+2*2).
 { unfold lin3v16_modes.uOne,lin3e705_end.turnsLeft,lin3e705_gate.tailPairs in *. clear - U4.
   generalize dependent (lin3e137_cnt.cntA (S n) false). generalize (lin3e705_end.leftCount (S n)) (lastTurn (level n)). intros a b c U4.
   set (X:=c-2*(18+4*S b)-a) in *. pose proof (Nat.div_mod_eq X 2) as D1.
   assert (E2:c-2*(18+4*b)-a=X+4*2) by (unfold X;clear - U4 D1;lia).
   rewrite E2,Nat.div_add by discriminate. reflexivity. }
 rewrite E,Nat.even_add in O. destruct (Nat.even (lin3e705_end.turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n)))));[discriminate O|reflexivity].
Qed.
Lemma mod4_of8 k : k mod 8=2 -> k mod 4=2.
Proof. intro M. pose proof (Nat.div_mod_eq k 8) as D. pose proof (Nat.div_mod_eq k 4) as F. pose proof (Nat.mod_upper_bound k 4 ltac:(lia)). lia. Qed.
Ltac stop1 L := left;left;apply stops_ok;exact L.
Lemma drop_at n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> k mod 4=2 \/ k mod 4=3 -> lin3xu9_reg.dropTwo k (lastTurn k) -> StopAt n z.
Proof. intros n k Kz Z1 [E|E] D;left;[exact (lin3xu9_reg.drop_stop_pinch n0 z Kz Z1 E D)|exact (lin3xu9_reg.drop_stop_fold n0 z Kz Z1 E D)]. Qed.

(* the two laws of the short word, called on the room itself *)
Lemma poly_small P : 64<=P -> (1000*Z.of_nat P<=lin3e93_sweep.p4 (2*P))%Z.
Proof.
 intro H. rewrite lin3e93_sweep.p4_eq. replace (Z.of_nat (2*P)) with (2*Z.of_nat P)%Z by lia. rewrite Z.pow_mul_r by lia. change (4^2)%Z with 16%Z.
 induction H as [|m H IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma strip_band k : 6<=k -> lin3xs8_grest.shortBand k (lastTurn k) -> lin3w59_read.switchBand k (lastTurn k).
Proof. intros K H. apply (lin3w60_band.switch_band k K). unfold lin3w60_band.switchFour. cbv zeta. unfold lin3xs8_grest.shortBand in H. cbv zeta in H. pose proof (pow_pos k) as P. clear - H P. lia. Qed.
(* The cover for the stop, pinch and fold. *)
Theorem full_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xs8_band.fullFour k (lastTurn k) -> StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt W. assert (K:6<=k) by (clear - Kz;lia).
 pose proof (lin3xv1_date.root_before_stop k K) as Cq.
 destruct (mark_split k ltac:(clear - Cq;lia)) as [J|J].
 - right. split;[exact J|]. split;[exact W|]. exact (lin3xs8_stop.ok_full n0 z Kz Z1 Rt W Cq J).
 - left. exact (lin3xs8_stop.ok_full_gone n0 z Kz Z1 P64 Rt W Cq (lin3x05_shape.root_big n z Kz) J).
Qed.
Theorem cover_two n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossTwo ->
 (2^pK k<=5*(1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_two k.
Proof.
 intros n k Kz Z1 P64 Rt St B2. pose proof (pow_pos k) as A0.
 destruct (Z_lt_le_dec (60*(1021*measured k (lastTurn k))) (13*2^pK k)) as [Hi|Lo].
 2:{ assert (Lo':(13*2^pK k<=60*1021*measured k (lastTurn k))%Z) by (clear - Lo;lia). stop1 (lin3xu6_stop.two_all n0 z Kz Z1 P64 Rt (conj St Lo')). }
 destruct (Z_lt_le_dec (4091*2^pK k) (19208*(1021*measured k (lastTurn k)))) as [L|L].
 2:{ left. apply (drop_at n0 z Kz Z1 Rt). split;[exact L|]. fold n k. clear - B2 A0. lia. }
 destruct Rt as [M|M];[right;exact (conj (conj Hi L) (or_introl M))|].
 destruct (Z_lt_le_dec (69000*2^pK k) (320320*(1021*measured k (lastTurn k)))) as [L1|L1];[right;exact (conj (conj Hi L) (or_intror (or_introl L1)))|].
 destruct (Z_lt_le_dec (14*(1021*measured k (lastTurn k))) (3*2^pK k)) as [L2|L2];[right;exact (conj (conj Hi L) (or_intror (or_intror L2)))|].
 stop1 (lin3xs4_more.late_stop_pass n0 z Kz Z1 M P64 St (conj L1 L2)).
Qed.
Theorem merge_two_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 (5*(1021*measured k (lastTurn k))<2^pK k /\ 2^pK k<=160*(1021*measured k (lastTurn k)))%Z -> StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt (B1 & B2). pose proof (pow_pos k) as P.
 assert (L:(19208*(1021*measured k (lastTurn k))<=4091*2^pK k)%Z) by (clear - B1 P;lia).
 destruct (lin3xu9_reg.full_or_drop k (lastTurn k) ltac:(clear - P64;lia) B2 L) as [F|F].
 - left. apply stops_ok. apply (lin3xs4_stop.stop_one n0 z lin3y03_num.Full Kz Z1 P64).
   + exact Rt.
   + split;[exact F|]. change (level (S n0)) with k. clear - B1 P. lia.
 - exact (drop_at n0 z Kz Z1 Rt F).
Qed.
Theorem three_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossThree -> StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 Rt St. apply stops_ok.
 destruct (Z_lt_le_dec (15*256*1021*measured k (lastTurn k)) (4*2^pK k)) as [L|L].
 - destruct Rt as [E|E];[exact (lin3xs4_more.strip_stop n0 z Kz Z1 E (conj St L))|exact (lin3xs4_more.fold_strip_stop n0 z Kz Z1 E (conj St L))].
 - apply (lin3xs4_stop.stop_one n0 z lin3y03_num.Three Kz Z1 P64).
   + exact Rt.
   + split;[exact St|right;exact L].
Qed.
Theorem cover_four n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossFour ->
 (2^pK k<=5*(1021*256*1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_four k.
Proof.
 intros n k Kz Z1 P64 Rt St B2.
 destruct (Z_lt_le_dec (60*(1021*256*1021*measured k (lastTurn k))) (13*2^pK k)) as [Hi|Lo];[right;exact (conj Hi B2)|].
 assert (Lo':(13*2^pK k<=60*256*1021*1021*measured k (lastTurn k))%Z) by (clear - Lo;lia). stop1 (lin3xu6_stop.four_all n0 z Kz Z1 P64 Rt (conj St Lo')).
Qed.
Lemma strip_law n : let k:=level n in let q:=lastTurn k in let P:=lin3e35_kap.PK k in let rest:=Z.of_nat (lin3w59_word.restOf n q) in 6<=k -> lin3xs8_sharp.hBand 459000 461400 k q ->
 lin3w59_word.collideAt n q \/ (40*lin3e93_sweep.p4 (2*P)-20*Z.of_nat P<rest<44*lin3e93_sweep.p4 (2*P))%Z.
Proof.
 intros k q P rest K H. destruct (lin3xs8_sharp.sharp_rest n q 459000 461400 ltac:(lia) ltac:(lia) ltac:(lia) K H) as (M & B). cbv zeta in B. fold k in B. fold P rest in B.
 pose proof (lin3e111_conv.p4_pos (2*P)) as Xp. pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as Big.
 assert (P6:64<=P) by (unfold P,lin3e35_kap.PK;clear - Big;lia).
 assert (EX:lin3e93_sweep.p4 (2*P)=(4^Z.of_nat P*4^Z.of_nat P)%Z) by (rewrite lin3e93_sweep.p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
 assert (Sm:(1000*Z.of_nat P<=lin3e93_sweep.p4 (2*P))%Z) by exact (poly_small P P6).
 destruct (Z_le_gt_dec (44*lin3e93_sweep.p4 (2*P)) rest) as [R|R].
 - left. intros G0 RP _. apply lin3xg0_room.collide_from_room;[lia|exact M| |exact RP]. assert (G:(44*(4^Z.of_nat P*4^Z.of_nat P)<=rest<=200*(4^Z.of_nat P*4^Z.of_nat P))%Z) by (rewrite <-EX;clear - R B Xp;lia). exact G.
 - destruct (Z_le_gt_dec rest (40*lin3e93_sweep.p4 (2*P)-20*Z.of_nat P)) as [T|T];[|right;clear - R T;lia].
   left. apply lin3w59_bridge.collide_at. fold k q P. apply (lin3w58_band.tight_of_rest P _ P6 M). right. fold rest. clear - T B Sm Xp. lia.
Qed.
Theorem cover_merge_four n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 (5*(1021*256*1021*measured k (lastTurn k))<2^pK k /\ 2^pK k<=160*(1021*256*1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt (B1 & B2). assert (K:6<=k) by (clear - Kz;lia).
 destruct (Z_lt_le_dec (75*(1021*256*1021*measured k (lastTurn k))) (11*2^pK k)) as [Hi|Lo];[left;exact (full_all n0 z Kz Z1 P64 Rt (conj Hi B2))|].
 destruct (Nat.eq_dec (k mod 8) 2) as [M|M];[|right;left;exact (conj M (conj B1 Lo))].
 assert (Sw:lin3xg0_rest.gapFour k (lastTurn k) -> StopAt n z).
 { intro G. destruct (lin3xg0_rest.gap_facts n (lastTurn k) K G) as (_ & St & Bd & Co).
   left. apply stops_ok. exact (lin3xs4_more.switch_pass n0 z Kz Z1 P64 (mod4_of8 _ M) St Bd Co (gate_odd n z Kz M)). }
 unfold lin3xg0_rest.gapFour,lin3w58_rest.tightFour,lin3xg0_rest.roomFour in Sw. cbv zeta in Sw.
 set (w:=(1021*256*1021*measured k (lastTurn k))%Z) in *.
 destruct (Z_lt_le_dec (4631*2^pK k) (24000*w)) as [L1|L1];[right;right;left;split;[exact M|left;exact (conj B1 L1)]|].
 destruct (Z_le_gt_dec (4614*2^pK k) (24000*w)) as [L2|L2];[left;exact (Sw (or_introl (conj L2 L1)))|].
 destruct (Z_lt_le_dec (4590*2^pK k) (24000*w)) as [L3|L3];[|].
 { assert (H:lin3xs8_sharp.hBand 459000 461400 k (lastTurn k)) by (pose proof L3 as L3';pose proof L2 as L2';unfold w in L3',L2';unfold lin3xs8_sharp.hBand;cbv zeta;clear - L3' L2';lia).
   destruct (strip_law n K H) as [Co|G];[|right;right;right;split;[exact M|split;[split;[exact L3|exact (Z.gt_lt _ _ L2)]|exact G]]].
   left. left. apply stops_ok. pose proof (lin3xs8_sharp.hband_short 459000 461400 k (lastTurn k) ltac:(lia) ltac:(lia) H) as Sb.
   exact (lin3xs4_more.switch_pass n0 z Kz Z1 P64 (mod4_of8 _ M) (lin3xs8_grest.short_stop _ _ Sb) (strip_band _ K Sb) Co (gate_odd n z Kz M)). }
 destruct (Z_le_gt_dec (4212*2^pK k) (24000*w)) as [L4|L4];[left;exact (Sw (or_intror (conj L4 L3)))|].
 right;right;left;split;[exact M|right;split;[clear - L4;lia|exact Lo]].
Qed.
Theorem stop_cover n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. assert (K:6<=k) by (clear - Kz;lia).
 destruct (lin3e699_bound.turn_spec k K) as (_ & Top & _). unfold lin3e699_guard.turnsOK in Top. apply Z.ltb_ge in Top. rewrite lin3w02_s16gen.charge_measured in Top.
 pose proof (cover_two n0 z Kz Z1 P64 Rt) as C2. pose proof (merge_two_all n0 z Kz Z1 P64 Rt) as M2. pose proof (cover_four n0 z Kz Z1 P64 Rt) as C4. pose proof (cover_merge_four n0 z Kz Z1 P64 Rt) as M4.
 pose proof (lin3xu5_stop.one_whole_stop n0 z Kz Z1 P64 Rt) as C1. pose proof (three_all n0 z Kz Z1 P64 Rt) as C3.
 cbv zeta in C1,C2,C3,C4,M2,M4. fold n k in C1,C2,C3,C4,M2,M4.
 unfold lin3e787_stop.chooseStop in C1,C2,C3,C4. cbv zeta in C1,C2,C3,C4. set (y:=measured k (lastTurn k)) in *.
 destruct (Z.leb_spec (2^pK k) (5*y)) as [E1|E1];[left;left;exact (C1 eq_refl)|].
 destruct (Z.leb_spec (2^pK k) (5*1021*y)) as [E2|E2].
 { destruct (C2 eq_refl ltac:(clear - E2;lia)) as [H|H];tauto. }
 destruct (Z.leb_spec (2^pK k) (160*1021*y)) as [E3|E3].
 { left. apply M2. clear - E2 E3. lia. }
 destruct (Z.leb_spec (2^pK k) (5*256*1021*y)) as [E4|E4];[left;left;exact (C3 eq_refl)|].
 destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*y)) as [E5|E5].
 { destruct (C4 eq_refl ltac:(clear - E5;lia)) as [H|H];tauto. }
 destruct (M4 ltac:(clear - E5 Top;lia)) as [H|[H|[H|H]]];tauto.
Qed.
End lin3xv1_cover.

Module lin3xv1_kid.
(* The stop on the child (k mod 4 = 0), with the same quantities A = 2^pK k and y = measured k (lastTurn k) as on pinch and fold. stop_split is the case
   split by the stop; KID_two, KID_merge_four and KID_mark name the intervals that the laws up to here leave out. lin3ya5_stops.kid_stop covers them. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3y03_num lin3xv1_cover.
Local Open Scope nat_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3e223_place.upperP.
Section Gaps.
Variable k : nat.
Local Notation A := (2^pK k)%Z.
Local Notation x := (1021*measured k (lastTurn k))%Z.
Local Notation w := (1021*256*1021*measured k (lastTurn k))%Z.
Definition KID_two : Prop := (60*x<13*A /\ 4091*A<19208*x)%Z.             (* CrossTwo, 60/13 < R < 19208/4091. *)
Definition KID_merge_four : Prop := (5*w<A /\ 11*A<=75*w)%Z.              (* MergeFour, 5 < R <= 75/11 *)
Definition KID_mark : Prop := (75*w<11*A /\ A<=9*w)%Z /\ 0<markS k.       (* MergeFour, 75/11 < R <= 9 with marker 0 still there one turn later. This never happens (lin3xv1_kidm.mark_empty). *)

End Gaps.
Lemma pk_nonneg k : (0<=pK k)%Z.
Proof.
Local Transparent lin3e83_law.pK.
unfold lin3e83_law.pK. lia. Qed.
(* the case split alone, for any conclusion G: trichotomy at every edge of chooseStop and of the laws *)
Local Opaque lin3e83_law.pK.
Lemma stop_split k (G:Prop) : 7<=k ->
 let q:=lastTurn k in let a:=(2^pK k)%Z in let x:=(1021*measured k q)%Z in let w:=(1021*256*1021*measured k q)%Z in
 (chooseStop k q=lin3e787_stop.CrossOne -> G) ->
 (lin3xm8_stop.twoLeanP k -> G) ->
 (stopP k Full -> G) -> (lin3xu9_reg.dropTwo k q -> G) ->
 (stopP k Three -> G) -> (lin3xp0_stop.threeWideP k -> G) -> (lin3xu6_stop.fourLeanP k -> G) -> (lin3xs8_band.fullFour k q -> G \/ KID_mark k) ->
 G \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_mark k.
Proof.
 intros K q a x w C1 C2 M2f M2w C3 C3w C4 M4.
 destruct (lin3e699_bound.turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K)) as (_ & Top & _). fold q in Top. unfold lin3e699_guard.turnsOK in Top. apply Z.ltb_ge in Top. rewrite lin3w02_s16gen.charge_measured in Top. fold a in Top.
 pose proof (pow_pos k) as A0. fold a in A0.
 assert (Ch:exists m,chooseStop k q=m) by (eexists;reflexivity). destruct Ch as (m & Ch). pose proof Ch as Def.
 unfold lin3e787_stop.chooseStop in Def. cbv zeta in Def. fold a in Def.
 destruct (Z.leb_spec a (5*measured k q)) as [E1|E1];[left;apply C1;rewrite Ch,<-Def;reflexivity|].
 destruct (Z.leb_spec a (5*1021*measured k q)) as [E2|E2].
 { rewrite <-Def in Ch. destruct (Z_lt_le_dec (60*x) (13*a)) as [H|H].
   - destruct (Z_lt_le_dec (4091*a) (19208*x)) as [L|L];[right;left;exact (conj H L)|left;apply M2w;split;[exact L|]]. fold q a. unfold x in *. clear - E2 A0. lia.
   - left. apply C2. split;[exact Ch|]. fold q a. unfold x in H. clear - H. lia. }
 destruct (Z.leb_spec a (160*1021*measured k q)) as [E3|E3].
 { assert (H3:(a<=160*(1021*measured k q))%Z) by (clear - E3;lia). assert (H:(19208*(1021*measured k q)<=4091*a)%Z) by (clear - E2 A0;lia).
   destruct (lin3xu9_reg.full_or_drop k q (pk_nonneg k) H3 H) as [F|F];[left;apply M2f|left;exact (M2w F)].
   split;[exact F|]. fold q a. clear - E1. exact E1. }
 destruct (Z.leb_spec a (5*256*1021*measured k q)) as [E4|E4].
 { rewrite <-Def in Ch. left. destruct (Z_lt_le_dec (15*256*1021*measured k q) (4*a)) as [H|H];[exact (C3w (conj Ch H))|exact (C3 (conj Ch (or_intror H)))]. }
 destruct (Z.leb_spec a (5*1021*256*1021*measured k q)) as [E5|E5].
 { rewrite <-Def in Ch. destruct (Z_lt_le_dec (60*w) (13*a)) as [H|H];[right;right;left;split;[exact H|fold q a;unfold w;clear - E5;lia]|].
   left. apply C4. split;[exact Ch|]. fold q a. unfold w in H. clear - H. lia. }
 destruct (Z_lt_le_dec (75*w) (11*a)) as [H|H].
 - assert (F:lin3xs8_band.fullFour k q) by (split;[exact H|fold a;clear - Top;lia]). destruct (M4 F);tauto.
 - right;right;right;left. split;[fold q a;clear - E5;lia|exact H].
Qed.
End lin3xv1_kid.

Module lin3xv1_kidm.
(* The child's stop with lin3xu1_kid.StopM as the good case: one stop with a law for each of the three kinds of root, free (KidStop), occupied (KidStopO)
   and first (StopAny).
   kid_cover_m : some StopM, or one of three intervals of the stop; lin3ya5_stops.kid_stop covers those.
   mark_empty : KID_mark of lin3xv1_kid is empty, because under R = 14.9999 the value at marker 0 is over the toll, hence over AP. *)
(* the toll test of the First root's lifted stop, in the integers it reads (R <= 14.99994) *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3y03_num lin3xv1_cover lin3xv1_kid.
Local Open Scope nat_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3e223_place.upperP.
Definition tollOK (k:nat) : Prop := (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*2^pK k<=3*lin3i20_start.cL20*4096*measured k (lastTurn k))%Z.
Lemma ap_toll k : 7<=k -> (AP (upperP k)<tollL (upperP k))%Z.
Proof. intro K. exact (proj1 (proj2 (proj2 (lin3e318_ratio.toll_ratio _ (lin3w13_rootg.reg_row k (PeanoNat.Nat.lt_le_incl _ _ K)))))). Qed.
(* marker 0 there means its value is at most AP *)
Lemma mark_value k : 0<markS k -> (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)) 0<=AP (upperP k))%Z.
Proof.
 intro M. unfold markS,lin3e659_bound.wideMarker in M. rewrite <-(lin3i08_join.root_scale k).
 match type of M with 0<lin3e653_find.boundary_at ?ok ?m => pose proof (proj2 (proj2 (lin3e653_find.boundary_spec ok m)) 0 M) as H end.
 cbv beta in H. apply Z.leb_le in H. exact H.
Qed.
Lemma toll_unmarked k : 7<=k -> (64<=pK k)%Z -> tollOK k -> markS k=0.
Proof.
 intros K P T. destruct (Nat.eq_dec (markS k) 0) as [E|E];[exact E|exfalso]. pose proof (mark_value k ltac:(clear - E;lia)) as V.
 pose proof (lin3x92_cap.toll_zero k K P T) as U. pose proof (ap_toll k K) as A. clear - V U A. lia.
Qed.
Lemma toll_low k : (2^pK k<=9*(1021*256*1021*measured k (lastTurn k)))%Z -> tollOK k.
Proof.
 intro H. unfold tollOK. set (y:=measured k (lastTurn k)) in *. set (a:=(2^pK k)%Z) in *.
 assert (Y:(0<=y)%Z) by (pose proof (pow_pos k) as P;fold a in P;clear - H P;lia).
 assert (N:(lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*(9*(1021*256*1021))<=3*lin3i20_start.cL20*4096)%Z) by (vm_compute;discriminate).
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact H]|].
 replace (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*(9*(1021*256*1021*y)))%Z with (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*(9*(1021*256*1021))*y)%Z by ring.
 apply Z.mul_le_mono_nonneg_r;[exact Y|exact N].
Qed.
Theorem mark_empty k : 7<=k -> (64<=pK k)%Z -> ~KID_mark k.
Proof. intros K P ((_ & R) & M). rewrite (toll_unmarked k K P (toll_low k R)) in M. exact (Nat.lt_irrefl 0 M). Qed.
Section Kid.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z).
Lemma K7m : 7<=k. Proof. clear - Ek. lia. Qed.

(* The child's stop: a law for every kind of root, or one of the intervals. *)
Local Notation StopM := lin3xu1_kid.StopM.
Lemma plain_m s mode : lin3ex4_kid.stopM s=Some mode -> stopP k s -> StopM n (hhOf s q) (cbOf s (PK k)).
Proof.
 intros Em SP. split;[|split].
 - exact (lin3xs4_kid.stop_plain n z s mode Ek K4 Pk Em SP).
 - exact (lin3xs4_kid.ostop_plain n z s mode Ek K4 Pk Em SP).
 - exact (lin3xs9_kid.stop_first n z s mode Ek K4 Pk Em SP).
Qed.
Lemma one_m : chooseStop k q=lin3e787_stop.CrossOne -> StopM n (18+4*q) (PK k+4).
Proof.
 intro St. split;[|split].
 - intros RC Sg. exact (lin3xu5_kid.kid_one n z Ek K4 Pk St RC Sg).
 - intros Od Ca Og. exact (lin3xu5_kid.kid_one_occ n z Ek K4 Pk St Od Ca Og).
 - intro Fi. split;[exact (lin3xs4_kid.sizes_of n One K7m)|]. destruct (lin3xu5_kid.kid_one_first n z Ek K4 Pk St Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
Qed.
Lemma two_m : lin3xm8_stop.twoLeanP k -> StopM n (hhOf Two q) (cbOf Two (PK k)).
Proof.
 intro T. split;[|split].
 - intros RC Sg. exact (lin3xu6_branch.kid_two_all n z Ek K4 Pk T RC Sg).
 - intros Od Ca Og. exact (lin3xu6_branch.kid_two_allO n z Ek K4 Pk T Od Ca Og).
 - intro Fi. destruct T as (St & Hi). destruct (Z_lt_le_dec (15*1021*measured k q) (4*2^pK k)) as [Lo|Lo].
   + split;[exact (lin3xs4_kid.sizes_of n Two K7m)|]. destruct (lin3xu6_kid.kid_two_first n z Ek K4 Pk (conj St (conj Lo Hi)) Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
   + exact (lin3xs9_kid.stop_first n z Two _ Ek K4 Pk eq_refl (conj St (or_intror Lo)) Fi).
Qed.
Lemma four_m : lin3xu6_stop.fourLeanP k -> StopM n (hhOf Four q) (cbOf Four (PK k)).
Proof.
 intro T. split;[|split].
 - intros RC Sg. exact (lin3xu6_branch.kid_four_all n z Ek K4 Pk T RC Sg).
 - intros Od Ca Og. exact (lin3xu6_branch.kid_four_allO n z Ek K4 Pk T Od Ca Og).
 - intro Fi. destruct T as (St & Hi). destruct (Z_lt_le_dec (15*256*1021*1021*measured k q) (4*2^pK k)) as [Lo|Lo].
   + split;[exact (lin3xs4_kid.sizes_of n Four K7m)|]. destruct (lin3xu6_kid.kid_four_first n z Ek K4 Pk (conj St (conj Lo Hi)) Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
   + exact (lin3xs9_kid.stop_first n z Four _ Ek K4 Pk eq_refl (conj St (or_intror (lin3xu6_branch.four_low _ _ Lo))) Fi).
Qed.
Lemma drop_m : lin3xu9_reg.dropTwo k q -> StopM n (hhOf Three q) (cbOf Three (PK k)).
Proof. intro B. split;[exact (lin3xu9_test.drop_free n z Ek K4 Pk B)|]. split;[exact (lin3xu9_test.drop_occ n z Ek K4 Pk B)|exact (lin3xu9_test.drop_first n z Ek K4 Pk B)]. Qed.
Lemma full_m : lin3xs8_band.fullFour k q -> StopM n (18+4*q) (PK k+4).
Proof.
 intro W. pose proof K7m as K. pose proof (lin3xv1_date.root_before_stop k (PeanoNat.Nat.lt_le_incl _ _ K)) as Cq. pose proof (lin3x05_shape.root_big n z Ek) as Big.
 destruct (lin3w41_level.lift_sides n z Ek) as (Rm & U4). pose proof (lin3xs4_kid.sizes_of n One K) as Sz.
 destruct (Nat.eq_dec (markS k) 0) as [M|M].
 - destruct (mark_split k ltac:(clear - Cq;lia)) as [J|J];[rewrite M in J;destruct (Nat.lt_irrefl 0 J)|].
   assert (F:lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3xs4_kid.KidStop n (18+4*q) (PK k+4)).
   { intros RC Sg. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kstop.full_kid_stop n z Ek K4 Pk W J Rm U4 Cq Big RC Sg)]. }
   assert (O:rootDate k mod 2=1 -> (contact k<=AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n (18+4*q) (PK k+4)).
   { intros Od Ca Og. split;[exact Sz|]. exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs8_kstop.full_occ_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kstop.full_occ_stop n z Ek K4 Pk W J Rm U4 Cq Big Od Ca Og)]. }
   split;[exact F|]. split;[exact O|]. intro Fi. split;[exact Sz|]. exists (lin3w37_stop.wideTail n).
   split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xx8_kfirst.full_stop_any n z Ek K4 Pk W J Rm U4 Cq Big Fi)].
 - assert (J:0<markS k) by (clear - M;lia).
   destruct (Z_lt_le_dec (9*(1021*256*1021*measured k q)) (2^pK k)) as [L|L];[|destruct (mark_empty k K Pk (conj (conj (proj1 W) L) J))].
   assert (Lf:lin3w41_band.liftFour k q) by (exact (conj L (proj2 W))). split;[|split].
   + intros RC Sg. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3w41_stop.lift_child_site n z Ek K4 Lf Rm J RC Sg)|exact (lin3w41_stop.lift_child_stop n z Ek K4 Lf Rm U4 J RC Sg)].
   + intros Od Ca Og. split;[exact Sz|]. exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs4_ostop.cap_lift_law n z Ek K4 Lf Rm Cq)|].
     exact (lin3xs4_ostop.cap_lift_stop n z Ek K4 Lf Rm U4 J (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) Od Ca Og).
   + intro Fi. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xs9_lift.lift_stop_any n z Ek K4 Lf Rm U4 J Fi)].
Qed.
Theorem kid_cover_m : (exists hh cb,StopM n hh cb) \/ KID_two k \/ GAP_four k \/ KID_merge_four k.
Proof.
 pose proof K7m as K.
 assert (H:(exists hh cb,StopM n hh cb) \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_mark k).
 { apply (stop_split k _ K).
   - intro S. do 2 eexists. exact (one_m S).
   - intro S. do 2 eexists. exact (two_m S).
   - intro S. do 2 eexists. exact (plain_m Full _ eq_refl S).
   - intro S. do 2 eexists. exact (drop_m S).
   - intro S. do 2 eexists. exact (plain_m Three _ eq_refl S).
   - intro S. do 2 eexists. exact (lin3xu1_kid.stop_strip n z Ek K4 Pk S).
   - intro S. do 2 eexists. exact (four_m S).
   - intro S. left. do 2 eexists. exact (full_m S). }
 destruct H as [H|[H|[H|[H|H]]]];[tauto|tauto|tauto|tauto|destruct (mark_empty k K Pk H)].
Qed.
End Kid.
End lin3xv1_kidm.

Module lin3xv2_kid.
(* The occupied gap of the child always holds: at every level k >= 7 with 64 <= pK k and an odd root date, lin3x05_child.occGap k holds (the marker S C /
   2 + 1 of date C+1 stands at least two past the wide marker).
   Reason: the root date's window (lin3exg_class.rwinx, odd) bounds paired^a Y from below by A; one date later and two markers lower the gain is
   paired^(a-1) lam2^4, and occGap needs only that lam2 2^35 A is at most that gain times cL20 4096 Y. This holds with about 27 bits to spare, by the
   constant inequality 2^37 mu^2 Ex <= lam1 2^32 lam2^2 cL20 4096 (const_ok, vm_compute). No premise on the contact, the residue or the route. *)
Local Open Scope Z_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation paired := lin3e697_power.paired.
Local Opaque lin3e671_law.rootDate lin3e83_law.pK.
Lemma const_ok : 2^37*(lin3e27_geo.muL lin3e27_geo.lam2)^2*lin3exg_edge.Ex<=68317413375*2^32*lin3e27_geo.lam2^2*(lin3i20_start.cL20*4096).
Proof. vm_compute. discriminate. Qed.
Theorem occ_gap_always k : (7<=k)%nat -> 64<=pK k -> (rootDate k mod 2=1)%nat -> lin3x05_child.occGap k.
Proof.
 intros K P Od. destruct (lin3exg_class.rwinx_exists k (PeanoNat.Nat.lt_le_incl _ _ K)) as (a & ev & A2 & W).
 destruct (lin3exg_class.a_range k a ev (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) W) as (R1 & _).
 pose proof (lin3exg_class.date_of_window k a ev (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) W) as D.
 destruct ev.
 { exfalso. rewrite D in Od. replace (Z.to_nat (2*a+0)) with (2*Z.to_nat a)%nat in Od by lia. rewrite Nat.mul_comm,Nat.Div0.mod_mul in Od. discriminate. }
 assert (Dn:rootDate k=(2*Z.to_nat a+1)%nat) by (rewrite D;lia).
 apply (lin3ex7_c_w28_child.occ_gap k (Z.to_nat (a-1)) K P).
 - rewrite (lin3ex7_c_y03_gap.mark_next (rootDate k) (Z.to_nat a) Dn). lia.
 - rewrite (lin3ex7_c_y03_gap.gain_ev lin3e27_geo.lam2 (S (rootDate k)) (a-1) 4 ltac:(rewrite Dn;lia) ltac:(lia) ltac:(lia)).
   unfold lin3exg_class.rwinx in W. unfold lin3exf_root.XR in W. unfold lin3e309_factors.base_power.
   set (Y:=lin3e83_law.Yq k 20 5) in *. set (AA:=2^pK k) in *.
   assert (Y0:0<Y) by (unfold Y;rewrite lin3exd_stop.Yq_closed;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
   assert (Pe:paired^a=paired^(a-1)*(lin3e27_geo.muL lin3e27_geo.lam2*lin3e27_geo.lam2)) by (replace a with (a-1+1) at 1 by lia;rewrite Z.pow_add_r,Z.pow_1_r by lia;reflexivity).
   rewrite Pe in W. destruct W as (_ & W).
   set (g:=paired^(a-1)) in *. assert (G0:0<=g) by (unfold g;apply Z.pow_nonneg;vm_compute;discriminate).
   set (mu:=lin3e27_geo.muL lin3e27_geo.lam2) in *. set (l:=lin3e27_geo.lam2) in *. set (E:=lin3exg_edge.Ex) in *. set (c:=lin3i20_start.cL20*4096) in *.
   pose proof const_ok as Co. fold mu l E c in Co.
   assert (L1:0<68317413375*2^32) by reflexivity.
   assert (gY:0<=g*Y) by (clear - A2 K L1 P Pe R1 Y Y0 g l mu; lia).
   apply (Z.mul_le_mono_pos_l _ _ (68317413375*2^32) L1).
   assert (S1:68317413375*2^32*(l*2^35*AA)=l*2^35*(68317413375*2^32*AA)) by ring.
   assert (Lp:0<l) by reflexivity.
   assert (S2:l*2^35*(68317413375*2^32*AA)<=l*2^35*(4*mu*E*(g*(mu*l)*Y))) by (apply Z.mul_le_mono_nonneg_l;[(clear - A2 K L1 Lp P Pe R1 g l mu; lia)|(clear - AA E W Y g l mu; lia)]).
   assert (S3:l*2^35*(4*mu*E*(g*(mu*l)*Y))=(2^37*mu^2*E)*(l^2*(g*Y))) by ring.
   assert (S4:(2^37*mu^2*E)*(l^2*(g*Y))<=(68317413375*2^32*l^2*c)*(l^2*(g*Y))) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;[lia|exact gY]|exact Co]).
   assert (S5:(68317413375*2^32*l^2*c)*(l^2*(g*Y))=68317413375*2^32*(g*l^4*(c*Y))) by ring.
   change ((mu*l)^(a-1)) with g. (clear - A2 AA E K L1 Lp P Pe R1 S2 S4 Y Y0 c g gY l mu; lia).
Qed.
End lin3xv2_kid.

Module lin3ya4_gen.
(* The child's site behind every root, over any list of rows that passes.
   SiteG : from beforeTwo to the child's site, whatever the root: site_plain (a root of rootCase), site_occ (an occupied root, enterOcc). *)
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap
 lin3e91_chain lin3e699_guard lin3e706_single lin3e706_join lin3e107_cfold lin3e112_join lin3f10_guard lin3e714_reserve lin3e787_seed lin3e504_hist
 lin3e714_train lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3e93_sweep lin3e20_zone
 lin3e756_wide lin3f29_tail lin3f30_ten lin3e584_row lin3e786_switch lin3e786_test lin3e137_cnt lin3e705_end lin3f18_sweep lin3e659_bound
 lin3e729_caller lin3e716_iter lin3e768_choose lin3f27_fold lin3e653_start lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry
 lin3f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3f31_ten
 lin3f85_top lin3i30_top lin3v17_cstep lin3v19_hbot lin3w37_chain.
Local Open Scope nat_scope.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Notation childSiteX := lin3w37_stop.childSiteX.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP secondOut.
Definition SiteG n (TD:tailRel) : Prop := forall U c,lin3e729_inner.beforeTwo n U c -> exists dst,c -[tm]->+ dst /\ childSiteX n TD U dst.
Theorem site_plain n (TD:tailRel) : let k:=level n in 7<=k -> lin3e786_test.secondOK k=true -> lin3e696_law.rootCase k (rootDate k) -> lin3w37_stop.siteLawX n TD -> SiteG n TD.
Proof.
 intros k K S2 RC Law U c B. destruct (lin3e786_fields.to_root n U c (PeanoNat.Nat.lt_le_incl _ _ K) (proj1 (lin3e786_test.second_decides k (PeanoNat.Nat.lt_le_incl _ _ K)) S2) B) as (root & P & At).
 destruct (lin3e787_site.root_site n U root (PeanoNat.Nat.lt_le_incl _ _ K) RC At) as (edge & Go & Site). destruct (Law U edge Site) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Go) Run) End).
Qed.
Theorem site_occ n (TD:tailRel) : let k:=level n in 7<=k -> lin3e786_test.secondOK k=true -> lin3w43_face.enterOcc n -> lin3ex4_ostop.siteLawOX n TD -> SiteG n TD.
Proof.
 intros k K S2 En Law U c B. destruct (lin3e786_fields.to_root n U c (PeanoNat.Nat.lt_le_incl _ _ K) (proj1 (lin3e786_test.second_decides k (PeanoNat.Nat.lt_le_incl _ _ K)) S2) B) as (root & P & At).
 destruct (En U root At) as (edge & Go & Site). destruct (Law U edge Site) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Go) Run) End).
Qed.
End lin3ya4_gen.

Module lin3ya4_prop.
(* The child level as a product of propositions: any stop, any root, any row two.
   stop : StopK n fi hh cb: KidStop for a free root with the seed gap, KidStopO for an occupied root, StopAny for a First root (its First part is asked
   only of a First root).
   root : RootKid n fr, the root slot read into front fr, three classes; a First root is read from StopAny, so the seed gap is not asked of it.
   row two : TwoKid n mg fr3, read behind any front.
   HeadK : root and row two together (head_split gives it from the two). *)
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast.
Local Open Scope nat_scope.
Section WidthS.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation limit := lin3e714_train.limit.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Local Notation RootFrom := lin3xt3_head.RootFrom.
Local Notation TwoRead := lin3xt3_two.TwoRead.
Local Notation arriveE := lin3xt3_head.arriveE.
Local Notation arriveT := lin3xt3_head.arriveT.
Local Notation seedU := lin3xt3_head.seedU.
Local Notation seedB := lin3xt3_head.seedB.
Local Notation rootBottom := lin3e786_fields.rootBottom.
Local Notation occBottom := lin3x05_one.occBottom.
Local Notation KidHead := lin3xs4_kid.KidHead.
Local Notation KidHeadO := lin3xs4_kid.KidHeadO.
Local Notation HeadAny := lin3xs9_kid.HeadAny.
Local Notation StopM := lin3xu1_kid.StopM.
Local Notation MG n := (21+botMg (vK (level n)))%Z.
Local Notation FR n := (botFront FE (vK (level n))).
Definition none (n:nat) : nat := 0.
(* fi : the root's kind is First; the First part of the stop is asked for only then *)
Local Opaque lin3e223_place.upperP rootDate lastTurn PK.
Definition StopK n (fi:bool) hh cb : Prop := let k:=level n in
 (rootCase k (rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n hh cb) /\ (rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n hh cb) /\
 (fi=true -> rootFirst k (rootDate k) -> lin3xs9_kid.StopAny n hh cb).
Lemma stop_all n fi hh cb : StopM n hh cb -> StopK n fi hh cb.
Proof. intros (A & B & D). exact (conj A (conj B (fun _=>D))). Qed.
Definition HeadK n (fi:bool) la lb mg fr : Prop := let k:=level n in let C:=rootDate k in
 (rootCase k C /\ seedGap k /\ KidHead n la lb mg fr) \/ (C mod 2=1 /\ capped k /\ lin3x05_child.occGap k /\ lin3w43_face.enterOcc n /\ KidHeadO n la lb mg fr) \/
 (fi=true /\ rootFirst k C /\ HeadAny n la lb mg fr).
Definition RootKid n (fi:bool) fr : Prop := let k:=level n in let C:=rootDate k in
 (rootCase k C /\ seedGap k /\ RootFrom n (arriveE k) (seedU k) (seedB k) fr) \/
 (C mod 2=1 /\ capped k /\ lin3x05_child.occGap k /\ lin3w43_face.enterOcc n /\ C+4<=lastTurn k /\ RootFrom n (arriveE k) (S C) (occBottom k) fr) \/
 (fi=true /\ rootFirst k C /\ RootFrom n (arriveT k) C (rootBottom k) fr).
Definition TwoKid n mg fr3 : Prop := forall fr,TwoRead n fr mg fr3.
Lemma to_any n (TD:tailRel) hh cb : lin3xs9_part.stopAny n TD hh cb -> lin3xt3_head.StopTo n TD hh cb (arriveT (level n)) (rootDate (level n)) (rootBottom (level n)).
Proof.
 intros Pass. unfold lin3xt3_head.StopTo. cbv zeta. intros U h a t g R Fb Td Pay. destruct (Pass U h a t g R Fb Td Pay) as (Lt & X).
 split;[exact (le_n _)|]. split;[exact (Nat.le_succ_diag_r _)|]. split;[exact Lt|exact X].
Qed.
Theorem head_split n z fi fr mg fr3 : level n=z+7 -> RootKid n fi fr -> TwoRead n fr mg fr3 -> HeadK n fi none none mg fr3.
Proof.
 intros Kz [(RC & Sg & R)|[(Od & Ca & Og & En & Cq & R)|(Fb & Fi & R)]] Two.
 - left. split;[exact RC|]. split;[exact Sg|]. exact (lin3xt3_kid.kid_head n z fr mg fr3 Kz R Two).
 - right. left. split;[exact Od|]. split;[exact Ca|]. split;[exact Og|]. split;[exact En|]. exact (lin3xt3_kid.kid_head_occ n z fr mg fr3 Kz Cq R Two).
 - right. right. split;[exact Fb|]. split;[exact Fi|]. intros TD hh cb (C0 & _) Stop. exists (3*upperP (level n)+9). split;[exact (le_n _)|].
   exact (lin3xt3_head.head_two n z TD hh cb _ _ _ fr mg fr3 Kz C0 (to_any n TD hh cb Stop) R Two).
Qed.
(* Roots *)
Lemma first_any n rc : let k:=level n in let C:=rootDate k in 7<=k -> C<lastTurn k -> (forall c,33<=c -> lin3xs9_part.rootAny n rc c) -> RootFrom n (arriveT k) C (rootBottom k) F1.
Proof.
 intros k C K Cq H. destruct (H 33 (le_n _)) as (_ & Rc & Root). change (2*upperP k+6<=rc<=3*upperP k+7) in Rc.
 unfold lin3xt3_head.RootFrom. cbv zeta. fold k C. intros U y e _ _ Low Hi A. rewrite Nat.sub_diag.
 assert (E2:2*(upperP k+3)<=S (lastTurn k-C)*(upperP k+3)) by (apply Nat.mul_le_mono_r;clear -Cq;lia).
 destruct (Root U y e ltac:(fold k;clear -Low E2;lia) Low ltac:(fold k;clear -Hi;lia) A) as (o & l & e' & Run & M & D).
 exists o,l,e',(y+rc). split;[exact Run|]. split;[exact M|]. split;[clear -Low E2 Rc;lia|]. split;[clear -Rc;lia|exact D].
Qed.
Lemma mod4 a : a mod 4=0 \/ a mod 4=1 \/ a mod 4=2 \/ a mod 4=3.
Proof. pose proof (Nat.mod_upper_bound a 4 ltac:(lia)). lia. Qed.
Theorem root_first n : let k:=level n in let C:=rootDate k in 7<=k -> 12<=C -> C+4<=lastTurn k -> rootFirst k C -> exists fr,RootKid n true fr.
Proof.
 intros k C K C12 Cq Fi. assert (Cq3:C+3<=lastTurn k) by (clear -Cq;lia). assert (Lt:C<lastTurn k) by (clear -Cq;lia).
 destruct (mod4 C) as [M|[M|[M|M]]];eexists;right;right;(split;[reflexivity|]);(split;[exact Fi|]).
 - exact (lin3xt3_head.first_01 n FE K C12 Cq3 (or_introl (conj M eq_refl))).
 - exact (lin3xt3_head.first_01 n FV K C12 Cq3 (or_intror (conj M eq_refl))).
 - exact (first_any n _ K Lt (fun c _=>lin3xs9_part.root_two n c K Fi C12 M)).
 - exact (first_any n _ K Lt (fun c Hc=>lin3xs9_part.root_three n c K ltac:(clear -Hc;lia) Fi C12 M Cq3)).
Qed.
(* a First root with the seed gap may also be read as an ordinary one (a stop that pays the budget only, not the toll) *)

Lemma gap_of k : ~rootFirst k (rootDate k) -> seedGap k. Proof. intros NF Fi. exfalso. exact (NF Fi). Qed.
Theorem root_extra n fi : let k:=level n in let C:=rootDate k in 7<=k -> 12<=C -> C+4<=lastTurn k -> ~rootFirst k C -> lin3e696_last.rootFull k C -> C mod 4=1 \/ C mod 4=3 -> exists fr,RootKid n fi fr.
Proof.
 intros k C K C12 Cq NF Fu [M|M];eexists;left;(split;[right;left;exact Fu|]);(split;[exact (gap_of k NF)|]).
 - exact (lin3xt3_head.seed_V n (2*upperP k+7) K Cq (lin3xt3_kid.gr1 _) (lin3x04_heads.child_root_extra n K NF Fu C12 M)).
 - exact (lin3xt3_head.seed_F n _ K (lin3w41_head.child_root_full3 n K NF Fu C12 M Cq)).
Qed.
Theorem root_void n fi : let k:=level n in let C:=rootDate k in 7<=k -> 12<=C -> C+4<=lastTurn k -> lin3e670_initial.rootEmpty k C -> C mod 4=0 \/ C mod 4=2 -> exists fr,RootKid n fi fr.
Proof.
 intros k C K C12 Cq RP M. pose proof (proj1 (lin3v15_empty.empty_not_first k C (PeanoNat.Nat.lt_le_incl _ _ K) RP)) as NF. destruct M as [M|M];eexists;left;(split;[right;right;exact RP|]);(split;[exact (gap_of k NF)|]).
 - exact (lin3xt3_head.seed_V n (upperP k+4) K Cq (lin3xt3_kid.gr2 _) (lin3x04_heads.child_root_empty n K RP C12 M)).
 - exact (lin3xt3_head.seed_1 n (3*upperP k+7) K Cq (lin3xt3_kid.gr3 _) (lin3x52_root.child_root_empty2 n K RP C12 M)).
Qed.
(* Row two *)
Local Transparent lin3e786_switch.secondOut.
Theorem two_second n z : let k:=level n in k=z+7 -> lin3e786_switch.secondToll k=true -> 0<wideMarker (secondD k) (initialUpper k) (finalK k) -> lin3xs9_kid.rowTwo n -> TwoKid n (MG n) (FR n).
Proof.
 intros k Kz St Wm SE fr. assert (K:7<=k) by (clear -Kz;lia).
 pose proof (lin3xs9_kid.second_of n z Kz (match fr with F1 => true | _ => false end) SE) as (R3 & Sec). cbv zeta in Sec. fold k in Sec.
 unfold lin3xt3_two.TwoRead. cbv zeta. fold k. split;[exact R3|]. intros U y e (Y1 & Y2) A.
 assert (Cq:rootDate k<=P0K k) by (pose proof (lin3xv1_margin.root_margin10 k (PeanoNat.Nat.lt_le_incl _ _ K));pose proof (lin3f16_older.last_small k);lia).
 assert (Mc:finalK k<=rootDate k) by (unfold lin3e668_law.finalCall;pose proof (Nat.Div0.mul_div_le (rootDate k-12) 4);lia).
 assert (F976:976<=upperP k) by exact (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))).
 assert (Lim:y+finalK k<=limit (Pnx (upperP k))).
 { clear -Y2 Mc Cq. unfold limit in *.
Local Transparent lin3e223_place.upperP PK.
unfold upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 Local Opaque lin3e223_place.upperP PK.
 destruct (lin3v23_head.second_gaps_front 21 k (rootDate k) fr y e ltac:(lia) K ltac:(clear -Y1 F976;lia) Lim A) as (o1 & l1 & e1 & Run1 & M1 & W1 & D1).
 set (w:=wideMarker (secondD k) (initialUpper k) (finalK k)) in *.
 assert (Ga:lin3f27_link.gapAdj fr w<=1 /\ lin3f27_link.afterGaps fr w=(match fr with F1 => F1 | _ => FE end)) by (destruct w;[inversion Wm|destruct fr;cbn;split;try reflexivity;lia]).
 destruct Ga as (Ga & Af). rewrite Af in M1.
 assert (Y3:4*upperP k+45<=y+w-lin3f27_link.gapAdj fr w<=limit (upperP k)+upperP k+2+finalK k/2) by (clear -Y1 Y2 W1 Wm Ga;lia).
 assert (M1':lin3f17_row.rowAt 21 (Pnx (upperP k)) (match fr with F1 => true | _ => false end) (y+w-lin3f27_link.gapAdj fr w) 3 e1) by (destruct fr;exact M1).
 destruct (Sec _ e1 Y3 M1') as (o2 & l2 & e2 & y2 & Run2 & M2 & W2 & D2).
 exists (fun s=>o1 (o2 s)),(l1+l2),e2,y2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split.
 { unfold lin3xt3_two.twoGrow. cbv zeta. clear -W2 W1 Ga Wm. revert W2. generalize (S (finalK k-horizonX k)*(Pnx (upperP k)+3)). intros. lia. }
 unfold lin3e786_switch.secondOut. cbv zeta. fold k. rewrite St. rewrite D1,<-(D2 U). reflexivity.
Qed.

End WidthS.
End lin3ya4_prop.

Module lin3xw1_rows.
(* The child's rows from row three up have the same descriptors and sizes as the rows of lin3xu0_level.oldV when row three is not unpaid at an even date
   (rear_old). *)
(* The last front. *)
Import lin3e41_tow lin3e41_fin lin3e20_zone lin3e38_lvl lin3xu0_state lin3xv6_kind lin3xv6_link lin3xw1_row.
Local Open Scope nat_scope.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields lin3e566_law.thirdValue.
Lemma slot_two u a : 13<=u -> u mod 4=a -> (u-9) mod 4=(a+3) mod 4.
Proof.
 intros U A. pose proof (Nat.div_mod_eq u 4) as D. rewrite A in D. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as Ub. rewrite A in Ub.
 replace (u-9) with ((a+3)+(u/4-3)*4) by lia. apply Nat.Div0.mod_add.
Qed.
Lemma kidF_old k j f : 9<=rU k j -> kindOf k j=Tie \/ kindOf k j=Paid \/ kindOf k j=Tall -> Fact k j (kindOf k j) ->
 kidF k j f=if (match kindOf k j with Tie => lin3w12_level.isF1 f | _ => false end) then lin3w12_guards.backF1 ((rU k j-9) mod 4) else lin3w12_rowg.frontOf ((rU k j-9) mod 4).
Proof.
 intros U H F. unfold kidF. destruct H as [H|[H|H]];rewrite H in F|-*;cbn [Fact] in F.
 - rewrite <-F. exact (lin3w14_dec.front_tie4 _ _ _ f U).
 - exact (lin3w14_dec.front_cut4 _ _ _ _ f U (proj1 F)).
 - exact (lin3w14_dec.front_cut4 _ _ _ _ f U (proj1 F)).
Qed.
(* Row three at an odd date, paid or tied: the rows above keep their places. *)

Lemma third_old k : 7<=k -> lin3f34_rows.thirdRow k=lin3xu0_level.oldV k 1.
Proof. intro K. rewrite (lin3f58_third.third_row_eq k (PeanoNat.Nat.lt_le_incl _ _ K)). unfold lin3f34_rows.rowOf,lin3xu0_level.oldV. reflexivity. Qed.
Lemma above_old k i : lin3xt0_knum.rowR k i=lin3xu0_level.oldV k (S (S i)).
Proof. unfold lin3xt0_knum.rowR,lin3f34_rows.rowOf,lin3xu0_level.oldV. rewrite lin3xu0_row.up_date,lin3xu0_row.up_dead. reflexivity. Qed.
Lemma map_two (f g:nat -> lin3f27_fold.rowD) : (forall i,f i=g (S (S i))) -> forall len j,List.map f (List.seq j len)=List.map g (List.seq (S (S j)) len).
Proof. intro H. induction len as [|len IH];intro j;[reflexivity|]. cbn [List.seq List.map]. rewrite H,IH. reflexivity. Qed.
Lemma rear_old k z : 7<=k -> k=z+7 -> lin3e768_choose.extra k=false -> lin3f34_entry.rearRows k z=List.map (lin3xu0_level.oldV k) (List.seq 1 (2+z)).
Proof.
 intros K Kz Ex. rewrite (lin3xt0_knum.rear_list k z K Kz Ex),(third_old k K),(map_two _ _ (above_old k) (S z) 0). generalize (lin3xu0_level.oldV k). intro g. reflexivity.
Qed.
(* The two lists of rows agree. *)
Import lin3e223_place lin3e671_law lin3e668_law lin3e221_loop lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e725_tag lin3f27_fold
 lin3f27_link lin3f34_entry lin3f34_rows lin3f49_tail lin3f50_ten lin3e584_row lin3e684_depth lin3f55_class lin3e735_train lin3e735_read lin3e640_stop
 lin3e762_edge lin3f59_rows lin3v22_rows lin3f31_ten lin3f10_guard.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
End lin3xw1_rows.

Module lin3xw1_two.
(* Row two of the child from its kind alone, at any front below (TwoKid of lin3ya4_prop).
   two_ok : lin3e786_test.secondOK.
   two_kid : when row two is paid, odd or spent (not Carry) and its deadline is at least five dates on, TwoKid holds.
   two_paid : what the occupied roots ask of row two when it is paid. *)
Import lin3e41_tow lin3e9_unit lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3xu0_state lin3xv6_kind lin3xv6_link.
Local Open Scope nat_scope.
Local Notation rR := lin3xu0_row.rR.
Local Notation level := lin3e221_loop.level.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation tollL := lin3e227_upper.tollL.
Local Opaque tollL AP wideMarker rowPrice lin3e671_law.rootDate horizonX initialUpper lin3e668_law.finalCall.
Lemma deadline k : rM k 0=S (finalK k). Proof. reflexivity. Qed.
Section Two.
Variable k : nat.
Hypothesis K : 7<=k.
Hypothesis G : Good k 0.
Hypothesis Nc : kindOf k 0<>Carry.
Hypothesis Far : rU k 0+5<=rM k 0.
Lemma two_paid : kindOf k 0=Paid -> lin3e786_switch.secondToll k=true /\ 0<wideMarker (secondD k) (initialUpper k) (finalK k) /\
 5<=S (finalK k-horizonX k) /\ lin3w24_tight.endsPaid k (lin3e671_law.rootDate k) /\ (tollL (dP (secondD k))<=rowPrice (secondD k) (initialUpper k) (horizonX k))%Z /\ 2*(8*k+64)<=horizonX k.
Proof.
 destruct G as (U13 & F & Z0). intro E. rewrite E in F. destruct F as (Lt & Pd). pose proof (lin3ya2_lean.row_zero_big k K) as Bg.
 change (rU k 0) with (horizonX k) in *. change (rD k 0) with (secondD k) in *. change (rR k 0) with (initialUpper k) in *. rewrite deadline in *. replace (S (finalK k)-1) with (finalK k) in Z0 by lia.
 assert (H2:2<=horizonX k/2) by (apply Nat.div_le_lower_bound;lia).
 split;[unfold lin3e786_switch.secondToll;cbv zeta;apply Z.leb_le;exact Pd|]. split.
 { apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|exact Z0]. }
 split;[lia|]. split;[exact (conj H2 (conj Pd Z0))|]. split;[exact Pd|lia].
Qed.
Lemma two_ok : lin3e786_test.secondOK k=true.
Proof.
 unfold lin3e786_test.secondOK. cbv zeta. destruct G as (_ & F & _). destruct (kindOf k 0) eqn:E;cbn [Fact] in F.
 - rewrite (proj1 (two_paid E)). reflexivity.
 - unfold kindOf in E. destruct (_ =? _);[discriminate|]. destruct (_ <=? _)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_ =? 2);discriminate.
 - change (rU k 0=rM k 0) in F. lia.
 - destruct F as (_ & Od & _). change (rU k 0) with (horizonX k) in Od. rewrite Od. rewrite orb_true_r. reflexivity.
 - destruct F as (_ & M4 & Ch). change (rU k 0) with (horizonX k) in *. rewrite M4. change (rD k 0) with (secondD k) in Ch. change (rR k 0) with (initialUpper k) in Ch.
   apply orb_true_intro. right. apply andb_true_intro. split;[reflexivity|]. apply Z.leb_le. exact Ch.
 - exfalso. exact (Nc eq_refl).
Qed.
Lemma toll_no : (rowPrice (rD k 0) (rR k 0) (rU k 0)<tollL (dP (rD k 0)))%Z -> lin3e786_switch.secondToll k=false.
Proof. intro H. unfold lin3e786_switch.secondToll. cbv zeta. apply Z.leb_gt. exact H. Qed.
Lemma two_odd_of : kindOf k 0=Odd -> lin3xt3_two.oddTwo k.
Proof.
 destruct G as (_ & F & _). intro E. rewrite E in F. destruct F as (_ & Od & Jm & Cap & Ch & Toll & Ma & Mb). pose proof (lin3ya2_lean.row_zero_big k K) as Bg. pose proof (toll_no Ch) as St.
 change (rU k 0) with (horizonX k) in *. change (rD k 0) with (secondD k) in *. change (rR k 0) with (initialUpper k) in *. rewrite deadline in *. replace (S (finalK k)-1) with (finalK k) in Mb by lia.
 assert (Hs:S (horizonX k)/2=S (horizonX k/2)) by exact (lin3w18_low.half_odd _ Od).
 split;[exact St|]. split;[exact Od|]. split.
 { intros _. split;[exact Cap|]. intros _. left. rewrite <-Hs. exact Ma. }
 split;[lia|]. split;[lia|]. split;[exact Toll|]. exact (conj Ma Mb).
Qed.
Lemma two_low_of : kindOf k 0=Spent -> lin3x04_dec.lowDec k.
Proof.
 destruct G as (_ & F & _). intro E. rewrite E in F. destruct F as (Ev & M4 & _). pose proof (lin3ya2_lean.row_zero_big k K) as Bx. assert (Lt:rU k 0<rM k 0) by lia.
 pose proof (lin3xw1_row.even_keep k 0 K ltac:(lia) Lt Ev) as Kp. pose proof (lin3xw1_row.even_half k 0 K ltac:(lia) Lt Ev) as Wx.
 pose proof (lin3xu0_row.row_clear k 0 (S (rU k 0)) (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) ltac:(lia)) as Cl. pose proof (toll_no (proj1 (proj2 (proj2 (proj2 (proj2 Ev)))))) as St.
 rewrite deadline in *. replace (S (finalK k)-S (rU k 0)) with (finalK k-rU k 0) in Kp by lia.
 unfold lin3x04_dec.lowDec. cbv zeta. split;[exact M4|]. split;[exact St|]. split;[change (horizonX k) with (rU k 0);lia|]. split;[exact Wx|]. split;[exact Cl|exact Kp].
Qed.
End Two.
Section WidthS.
Theorem two_kid n z : let k:=level n in k=z+7 -> Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> exists mg fr3,(22<=mg<=23)%Z /\ lin3ya4_prop.TwoKid n mg fr3.
Proof.
 intros k Kz G Nc Far. assert (K:7<=k) by lia.
 destruct (kindOf k 0) eqn:E.
 - destruct (two_paid k K G Far E) as (St & Wm & E5 & Ep & _). do 2 eexists. split;[|exact (lin3ya4_prop.two_second n z Kz St Wm (or_intror (conj E5 Ep)))]. pose proof (lin3f27_fold.botMg_bound (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k))). unfold k in *. cbv zeta. lia.
 - exfalso. unfold kindOf in E. destruct (_ =? _);[discriminate|]. destruct (_ <=? _)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_ =? 2);discriminate.
 - exfalso. destruct G as (_ & F & _). rewrite E in F. change (rU k 0=rM k 0) in F. lia.
 - do 2 eexists. split;[|intro fr;exact (lin3xt3_two.two_odd n z Kz (two_odd_of k K G Far E) fr)]. apply lin3xt3_kid.mg_range.
 - do 2 eexists. split;[|intro fr;exact (lin3xt3_two.two_low n z fr Kz (two_low_of k K G Far E))]. apply lin3xt3_kid.mg_range.
 - exfalso. exact (Nc eq_refl).
Qed.
End WidthS.
End lin3xw1_two.

Module lin3ya1_gaps.
(* A size fact for the stop: pK k is at least 64 from level 6 on. *)
Import lin3r_rules lin3e221_loop lin3ex1_levels lin3ya0_free lin3ya1_cond lin3ya1_parts.
Local Open Scope nat_scope.
Lemma scale64 k : 6<=k -> (64<=lin3e83_law.pK k)%Z. Proof. intro K. refine (Z.le_trans _ _ _ _ (lin3exf_size.p_big k K)). lia. Qed.
End lin3ya1_gaps.

Module lin3ya4_prod.
(* Four size facts of a child level (sizes_k): the root date is at least 20 and at least 2(8k+64), and at least four turns before the last turn. *)
Import lin3r_rules lin3e221_loop lin3e699_guard lin3y03_num lin3w48_fast lin3xe2_num lin3ya0_free.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Section WidthS.

(* The dates of a child level. *)

Lemma sizes_k n z : level n=z+7 -> 12<=rootDate (level n) /\ 20<=rootDate (level n) /\ rootDate (level n)+4<=lastTurn (level n) /\ 2*(8*level n+64)<=rootDate (level n).
Proof. intro Kz. pose proof (lin3x05_shape.root_big n z Kz) as B. pose proof (lin3xv1_margin.root_margin4 (level n) ltac:(lia)) as M. cbv zeta in B. lia. Qed.

End WidthS.
End lin3ya4_prod.

Module lin3ya4_car0.
(* The head of the child's step when the rows of the entry and the rows walked differ (row two carries: its visit gives row three one more turn).
   HeadS sl : lin3w37_chain.childHeadX with sl moved from the rows' growth to the head's (sl = 0 is the ordinary head). *)
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap
 lin3e91_chain lin3e699_guard lin3e706_single lin3e706_join lin3e107_cfold lin3e112_join lin3f10_guard lin3e714_reserve lin3e787_seed lin3e504_hist
 lin3e714_train lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3e93_sweep lin3e20_zone
 lin3e756_wide lin3f29_tail lin3f30_ten lin3e584_row lin3e786_switch lin3e786_test lin3e137_cnt lin3e705_end lin3f18_sweep lin3e659_bound
 lin3e729_caller lin3e716_iter lin3e768_choose lin3f27_fold lin3e653_start lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry
 lin3f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3f31_ten
 lin3f85_top lin3i30_top lin3v17_cstep lin3v19_hbot lin3w37_chain.
Local Open Scope nat_scope.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP secondOut.
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3v23_chain.low10R lowa lowb).
Definition HeadS (sl:nat) n (TD:tailRel) hh rc cb (mg3:Z) fr3 : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 forall U h a t g R Fb,
  TD U h a t g R -> (L6K k<=g)%N ->
   exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rOK mg3 /\
   frontAt mg3 (Pnx P2) fr3 y e /\ low10R n hh cb<=y<=hi3-sl /\
   y+sl<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10 /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
End Low.
End lin3ya4_car0.

Module lin3ya4_car2.
(* slack k : what row three's raised deadline adds to the growth of the child's rows when row two carries; the head has it to spare. *)
Import Individual62 lin3e41_tow lin3e41_fin lin3e20_zone lin3e38_lvl lin3xu0_state lin3xv6_kind lin3xv6_link lin3xw1_row lin3xw1_rows lin3e223_place
 lin3e671_law lin3e668_law lin3e221_loop lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e725_tag lin3f27_fold lin3f27_link
 lin3f34_entry lin3f34_rows lin3f49_tail lin3f50_ten lin3e584_row lin3e684_depth lin3f55_class lin3e735_train lin3e735_read lin3e640_stop
 lin3e762_edge lin3f59_rows lin3v22_rows lin3f31_ten lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Definition slack (k:nat) : nat := dP (rD k 1)+3+rM k 1.
End lin3ya4_car2.
