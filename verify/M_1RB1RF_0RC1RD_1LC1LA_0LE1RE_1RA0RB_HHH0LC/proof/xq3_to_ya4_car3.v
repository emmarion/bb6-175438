(* 12 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e707_train e110_to_h08_path e111_to_e612_bound e131_to_f44_vnil e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e232_to_e493_land e239_to_e506_start
 e246_to_i25_sizes e259_to_i38_budget e27_to_e28_merge e289_to_f80_f31_ten e307_to_xi2_seed e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack
 e33_to_e115_p10 e343_to_e695_law e395_to_e761_measure e39_to_e365_tight e39_to_w08_pow e426_to_f44_endv e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e491_to_e706_join e499_to_e512_hit e547_to_h17_limit e56_to_e57_ev
 e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo
 e724_to_f80_f23_bottom e72_to_e76_stop e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear
 e764_to_xy4_read e774_to_xf2_cut e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e93_to_e612_life ex1_to_ya1_cond
 ex4_to_xf1_pass ex4_to_xt6_kid ex4_to_xv5_root ex7_to_ex7_pow ex7_to_xu3_back exv_to_exv_rows exv_to_yb1_paid f02_to_zq_fold f11_to_f80_f12_child
 f14_to_v07_marg f14_to_v16_word f15_to_w59_price f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop i02_to_v14_face i04_to_v06_grow i04_to_w08_occ
 i05_to_w59_pinchs i12_to_w12_guards i24_to_x05_three i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn v15_to_x01_empty v16_foldg_to_modes
 v16_to_xt6_lser v18_to_w43_level v19_to_w37_seed v20_to_xm9_room v21_cthree_to_cthree v23_to_x04_dec w12_to_w14_rootg w14_to_w14_head
 w14_to_x04_exits w14_to_xf5_mark w14_to_y03_kid w22_to_xh1_guard w24_to_xs9_two w26_to_xt4_ohead w41_to_xt3_two w41_to_xt7_root w60_to_xp0_stop
 x04_to_zg_exit x48_to_xt6_reg xd9_to_xv3_route xi2_to_xt2_prod xj2_to_xu6_route xm8_to_xu6_exit xp0_to_xt6_three xs7_to_xw4_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation TwoRead := lin3xt3_two.TwoRead.

Module lin3xq3_root.
(* Row three's visit at the bottom of the child's rows, at a root date 3 mod 4 (third_bottomB). *)
Import lin3b2_rle lin3e20_zone lin3e525_tick lin3e671_law lin3e223_place lin3e35_kap lin3f10_guard lin3e714_reserve lin3e714_train lin3e786_fields
 lin3e38_lvl lin3e786_switch lin3e668_law lin3e93_sweep lin3e557_fields lin3e720_land lin3e720_law lin3e722_place lin3e722_price lin3e724_save
 lin3e724_origin lin3e39_sz lin3e42_fast.
Local Open Scope nat_scope.
Local Opaque lin3e699_pin.measured lin3e716_iter.rearAfter lin3e653_start.horizonX lin3e712_rest.previousGaps lin3e699_guard.lastTurn
 lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom secondOut.
Section Third.
Local Opaque placed merged slots.
Theorem third_bottomB r X k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=3 ->
 Z.to_nat (r-536870911)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin r X KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+3*P+7) 3 e /\
  den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 destruct (lin3i24_root.third_facts k C (PeanoNat.Nat.lt_le_incl _ _ K) F L12 H) as (L & Pair). fold u P in Pair.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 pose proof (lin3f23_read.lift_any r X P KE 0 q 3 s R0 X0 ltac:(unfold Pnx in Q;lia) A) as A1.
 destruct (lin3i24_link.pair_plain (r+1) P _ _ q s R1 L Pair ltac:(lia) Lim A1) as (obj & len & e & Run & End & Dn).
 exists obj,len,e. split;[exact Run|].
 split;[replace (r+2)%Z with (r+1+1)%Z by lia;exact End|].
 unfold lin3xi2_seed.bottomB. cbv zeta. fold C. rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 H). fold u.
 unfold lin3e716_fields.originalRear. fold P. exact (Dn _).
Qed.
End Third.
End lin3xq3_root.

Module lin3xs4_ostop.
(* The occupied child stop of the wide and lift stops (marker saved, or gone with the toll paid) for any occupied contact: odd date, contact under AP and
   C < q. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap
 lin3e700_space lin3e91_chain lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3f02_site lin3e112_join
 lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3e716_rear
 lin3e715_saved lin3f16_older lin3f17_row lin3e93_sweep lin3v19_hbot lin3x04_pass lin3ex4_ostop.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter lin3e653_start.horizonX previousGaps lastTurn
 lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Theorem cap_sweep_next k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> 0<wideMarker d r (S q) -> 0<wideMarker d r q -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k ->
 C<=S C /\ S C<q /\ lin3e259_index.markerAt 2 (S C)<=P0K k /\ lin3e719_rewind.sweepable k (S C) (lin3e259_index.markerAt 2 (S C)) (S (S q-S C)).
Proof.
 intros C d r q K Ln LQ Odd Ca Gap.
 assert (Lq:0<wideMarker d r q) by exact LQ.
 destruct (lin3x05_child.occ_sweep k K Lq Odd Ca Gap) as (Cq & Mb & Sw). fold C q in Mb,Sw,Cq.
 split;[apply Nat.le_succ_diag_r|]. split;[exact Cq|]. split;[exact Mb|].
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C (PeanoNat.Nat.lt_le_incl _ _ K) F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d r in V.
 replace (S q-S C) with (S (q-S C)) by lia.
 intros a J. destruct (Nat.eq_dec a (S (q-S C))) as [E|E];[|exact (Sw a ltac:(lia))].
 subst a. pose proof (Ready (S (q-S C))) as Kp. cbv zeta. fold d r. cbn [lin3e716_iter.savedCount] in *.
 replace (S C+S (q-S C)) with (S q) in * by lia. replace (S C+(q-S C)) with q in * by lia.
 split;[exact Ln|]. split;[|split;[exact Kp|exact (lin3e718_law.previous_valid k q (PeanoNat.Nat.lt_le_incl _ _ K))]].
 destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
 pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
 change (lin3e663_rate.retreat 0) with 17 in Dn. lia.
Qed.
Theorem cap_lift_stop n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) ->
 0<wideMarker (lowD k 3) (due k 0) (S q) -> 0<wideMarker (lowD k 3) (due k 0) q -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k ->
 childStopOX n (occTail n) (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 W Rm U4 Ln LQ Odd Ca Gap. assert (K7:7<=k) by lia. intros U h a t g R Fb (-> & -> & -> & Cap & ->) Pay.
 destruct (cap_sweep_next k K7 Ln LQ Odd Ca Gap) as (Root & Lt & Mb & Sw).
 destruct (lin3w41_series.lift_series n q g (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (Ser & _ & Sm & _).
 exact (lin3w37_stop.lift_read n _ _ _ g Fb K7 K4 Rm U4 Ln Root Lt Mb Sw Ser Sm Pay Cap).
Qed.
Theorem cap_lift_law n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 rootDate k<q ->
 siteLawOX n (occTail n).
Proof.
 intros k q Ek K4 W Rm Choice U c Site. assert (K7:7<=k) by lia.
 destruct (lin3xe9_pass.last_rows k (PeanoNat.Nat.lt_le_incl _ _ K7) Choice) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3ex4_osite.occ_lift_site n U c K7 W Rm Site In Te M Fit Fo Di) as (mid & Run & Pay & At).
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3w41_series.lift_series n q (lin3e710_exact.externalGap k q) (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (_ & _ & _ & _ & _ & X & N).
 destruct (lin3f02_last.tail_child n (Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold occTail. cbv zeta. fold k q.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact (lin3w41_band.liftcap k q ltac:(lia) (lin3w41_band.chooses_lift k q K7 W))|reflexivity].
Qed.
End lin3xs4_ostop.

Module lin3xs4_kid.
(* The child level (0 mod 4) as a product of independent parts. They meet in these numbers: the size pair (hh,cb) of the stop, the drop rc of the root,
   the margin and front (mg,fr) behind row two and the two lower bounds la, lb.
   KidStop / KidStopO : the stop (free root / occupied root) reaches its exit;
   KidHead / KidHeadO : root and row two walk from any stop's exit. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation upperP := lin3e223_place.upperP.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation childHeadX := lin3w37_chain.childHeadX.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Definition sizes n hh cb : Prop := 33<=cb<=4*PK (level n)+9 /\ 8*lastTurn (level n)+36<=2*hh<=8*lastTurn (level n)+42.
Definition KidStop n hh cb : Prop := sizes n hh cb /\ exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD hh cb.
Definition KidStopO n hh cb : Prop := sizes n hh cb /\ exists TD:tailRel,lin3ex4_ostop.siteLawOX n TD /\ lin3ex4_ostop.childStopOX n TD hh cb.
Definition KidHead n la lb mg fr : Prop := forall (TD:tailRel) hh cb,sizes n hh cb -> lin3w37_stop.childStopX n TD hh cb ->
 exists rc,rc<=3*upperP (level n)+9 /\ childHeadX la lb n TD hh rc cb mg fr.
Definition KidHeadO n la lb mg fr : Prop := forall (TD:tailRel) hh cb,sizes n hh cb -> lin3ex4_ostop.childStopOX n TD hh cb ->
 exists rc,rc<=6*upperP (level n)+18 /\ childHeadX la lb n TD hh rc cb mg fr.
Definition lineStep n z (src:Q*tape) : Prop := exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
(* The stops. *)
Lemma sizes_of n s : 7<=level n -> sizes n (hhOf s (lastTurn (level n))) (cbOf s (PK (level n))).
Proof. exact (fun K=>size_ok (level n) s K). Qed.
Lemma ostop_of_mode n mode hh c0 : lin3x05_child.siteLawO n mode -> lin3x05_child.childStopO n mode hh c0 ->
 exists TD:tailRel,lin3ex4_ostop.siteLawOX n TD /\ lin3ex4_ostop.childStopOX n TD hh c0.
Proof.
 intros Law Stop. exists (fun U=>lin3f01_site.tailData n (lastTurn (level n)) (lin3x05_site.occRear (level n) U) mode). split.
 - exact Law.
 - unfold lin3ex4_ostop.childStopOX. cbv zeta. intros U h a t g R Fb Td Pay. unfold lin3x05_child.childStopO in Stop. cbv zeta in Stop.
   destruct (Stop U h a t g R Fb Td Pay) as (E & X). rewrite E in *. exact X.
Qed.
Import lin3ya0_z_ex4_kid.
Section WidthS.
Theorem stop_plain n z s mode : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopM s=Some mode -> stopP k s ->
 rootCase k (rootDate k) -> seedGap k -> KidStop n (hhOf s q) (cbOf s (PK k)).
Proof. intros k q Ek K4 Pk Em SP RC Sg. split;[exact (sizes_of n s ltac:(fold k;clear -Ek;lia))|exact (stopX n z s mode Ek K4 Pk Em SP RC Sg)]. Qed.
Theorem ostop_plain n z s mode : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopM s=Some mode -> stopP k s ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk Em SP Odd Ca Og. split;[exact (sizes_of n s ltac:(fold k;clear -Ek;lia))|].
 destruct (lin3ya0_z_xj5_kid.stop_high n z s mode Ek K4 Pk Em SP Odd Ca Og) as (Law & Stop). exact (ostop_of_mode n mode _ _ Law Stop).
Qed.
End WidthS.
End lin3xs4_kid.

Module lin3xt3_head.
(* The child's head as a product: a stop (the counter arrives in front of the root slot), a root pass (any class) and a reading of row two, three separate parts.
   StopTo : the arrival, in any form A;  RootFrom : the root slot read from that arrival into front fr;  TwoRead (lin3xt3_two) : row two. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e699_guard lin3e706_single
 lin3e706_join lin3e112_join lin3f10_guard lin3e714_reserve lin3e787_seed lin3e714_train lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source
 lin3e668_law lin3f16_older lin3e93_sweep lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test lin3e695_law lin3e705_end lin3f55_rows
 lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start lin3f40_pay lin3f27_link lin3v19_hbot.
Local Open Scope nat_scope.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition arriveE k (y:nat) e : Prop := margin 19 (p4 (upperP k)) KE 0 y 3 e.
Definition arriveT k (y:nat) e : Prop := arriveE k y e \/ lin3w14_stop.tightRoot k /\ margin 19 (p4 (upperP k)) KV 0 (S y) 3 e.
Definition StopTo n (TD:tailRel) (hh cb:nat) (A:nat->_->Prop) (u:nat) (base:list run->list run) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 forall U h a t g R Fb,TD U h a t g R -> (L6K k<=g)%N ->
 C<=u /\ u<=S C /\ u<q /\ exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\ A y e /\
  turnsLeft m' hh*(PK k+3)+S (q-u)*(P+3)+cb<=y /\ y<=turnsLeft m' hh*(PK k+3)+S (q-u)*(P+3)+cb+3+2*P0K k /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (base U) 0inf).
Definition RootFrom n (A:nat->_->Prop) (u:nat) (base:list run->list run) fr : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 forall U y e,C<=u -> u<q -> S (q-u)*(P+3)+33<=y -> y+4*P+16<=limit P -> A y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx P) fr y' e' /\ 4*P+45<=y' /\ y+(u-C)*(P+3)<=y'<=y+(u-C)*(P+3)+3*P+9 /\
  den (base U) 0inf=obj (den (secondOut k C U) 0inf).
Theorem head_two n z (TD:tailRel) hh cb A u base fr mg3 fr3 : let k:=level n in
 k=z+7 -> 33<=cb<=4*PK k+9 -> StopTo n TD hh cb A u base -> RootFrom n A u base fr -> TwoRead n fr mg3 fr3 ->
 lin3w37_chain.childHeadX (fun _=>0) (fun _=>0) n TD hh (3*upperP k+9) cb mg3 fr3.
Proof.
 intros k Kz C0 Pass Root Two. assert (K7:7<=k) by lia. unfold lin3w37_chain.childHeadX. cbv zeta. fold k.
 set (q:=lastTurn k). set (C:=lin3e671_law.rootDate k). set (P:=upperP k).
 intros U h a t g R Fb Td Pay.
 destruct (Pass U h a t g R Fb Td Pay) as (Cu & Uc & Uq & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Cu,Uc,Uq,Run,Rw,Low,Up,I.
 set (uu:=turnsLeft (S n) hh) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1'. change (976<=P) in F1'.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (Yhi:y+4*P+16<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   clear -Up M1 M2 EP EK C0 F1'. rewrite ?EP in Up,M1,M2 |- *. rewrite ?EK in Up,M1,M2 |- *. lia. }
 destruct (Root U y e Cu Uq ltac:(fold k q P;clear -Low C0;lia) Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg & Y4 & Wy & I2).
 fold k q C P in Path,Mg,Y4,Wy,I2.
 destruct Two as (R3 & Two). fold k P in Two.
 assert (Vu:(u-C)*(P+3)<=P+3) by (assert (V:u-C<=1) by (clear -Uc;lia);pose proof (Nat.mul_le_mono_r _ _ (P+3) V);(clear - C H P;lia)).
 assert (EQ:S (q-C)*(P+3)=S (q-u)*(P+3)+(u-C)*(P+3)) by (rewrite <-Nat.mul_add_distr_r;f_equal;clear -Cu Uq;lia).
 destruct (Two U y2 e2 ltac:(clear -Y4 Wy Vu Yhi;lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
 fold C in D3. unfold lin3xt3_two.twoGrow in W3. fold C P in W3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|].
 split;[exact R3|]. split;[exact M3|].
 assert (Y3:y2<=limit P+P+2) by (clear -Wy Vu Yhi;lia).
 split.
 { unfold lin3v23_chain.low10R,baseH. cbv zeta. fold k q C P uu.
   split;[apply Nat.max_lub;[clear;lia|clear -Low Wy EQ W3;lia]|clear -Y3 W3;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P uu;clear -Up Wy EQ W3;lia|].
 rewrite I,I2,D3. reflexivity.
Qed.
(* The stops. *)
Definition seedU k : nat := if first_dec k (lin3e671_law.rootDate k) then lin3e671_law.rootDate k else S (lin3e671_law.rootDate k).
Definition seedB k (U:list run) := snd (lin3e787_seed.seedAt k U).
Lemma seed_le k : seedU k<=S (lin3e671_law.rootDate k).
Proof. unfold seedU. destruct (first_dec k (lin3e671_law.rootDate k)); generalize (lin3e671_law.rootDate k);intro;lia. Qed.
Lemma seed_u k U : fst (fst (lin3e787_seed.seedAt k U))=seedU k.
Proof.
 unfold seedU. destruct (first_dec k (lin3e671_law.rootDate k)) as [F|NF].
 - unfold lin3e787_seed.seedAt. cbv zeta. destruct (first_dec k (lin3e671_law.rootDate k)) as [_|X];[reflexivity|contradiction].
 - exact (lin3x04_heads.seed_date k U NF).
Qed.
Theorem to_seed n TD hh cb : lin3w37_stop.childStopX n TD hh cb -> StopTo n TD hh cb (arriveE (level n)) (seedU (level n)) (seedB (level n)).
Proof.
 intros Pass. unfold StopTo. cbv zeta. intros U h a t g R Fb Td Pay. pose proof (seed_u (level n) U) as Eu. unfold seedB.
 destruct (lin3e787_seed.seedAt (level n) U) as [[u j] base] eqn:Seed. cbn [fst snd] in Eu|-*.
 destruct (Pass U h a t g R Fb u j base Seed Td Pay) as (Cu & Lt & X). subst u.
 split;[exact Cu|]. split;[exact (seed_le (level n))|]. split;[exact Lt|exact X].
Qed.
Theorem to_occ n TD hh cb : let k:=level n in S (lin3e671_law.rootDate k)<lastTurn k -> lin3ex4_ostop.childStopOX n TD hh cb -> StopTo n TD hh cb (arriveE k) (S (lin3e671_law.rootDate k)) (lin3x05_one.occBottom k).
Proof.
 intros k Lt Pass. unfold StopTo. cbv zeta. intros U h a t g R Fb Td Pay. split;[exact (Nat.le_succ_diag_r _)|]. split;[exact (Nat.le_refl _)|]. split;[exact Lt|exact (Pass U h a t g R Fb Td Pay)].
Qed.
(* The roots, first class. *)

Lemma room4 n : let k:=level n in let P:=upperP k in 7<=k -> 976<=P /\ P=4*PK k+8.
Proof. intros k P K. split;[exact (proj1 (regPL k 1 ltac:(lia)))|unfold P,upperP,Pnx;lia]. Qed.

(* Roots that are not first. *)
Lemma not_first n gr mg X j fr : let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in 7<=k -> C+4<=lastTurn k -> ~rootFirst k C -> P+3<=gr<=4*P+12 -> (1<=mg<=21)%Z ->
 (forall U y e,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+16<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin mg (p4 (Pnx P)) X j (y+gr) 3 e' /\ den (seedB k U) 0inf=obj (den (secondOut k C U) 0inf)) ->
 (forall y e,margin 21 (p4 (Pnx P)) X j y 3 e -> frontAt 21 (Pnx P) fr y e) -> RootFrom n (arriveE k) (seedU k) (seedB k) fr.
Proof.
 intros k C P K7 Cq NF Gr Mg H Fr. unfold RootFrom. cbv zeta. fold k C P.
 assert (Es:seedU k=S C) by (unfold seedU;fold C;destruct (first_dec k C);[contradiction|reflexivity]). rewrite Es.
 set (q:=lastTurn k) in *. intros U y e _ Lt Low Hi A.
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 destruct (room4 n K7) as (F & EP). fold k P in F,EP.
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F;unfold Pnx;lia).
 destruct (H U y e ltac:(clear -Y4 Mg;lia) Hi A) as (o & l & e' & Run & M & D). exists o,l,e',(y+gr). split;[exact Run|].
 split;[exact (Fr _ _ (lin3i06_rear.margin_mono mg 21 _ _ _ _ _ _ Mg (lin3f27_link.p4_nonneg _) M))|].
 replace (S C-C) with 1 by lia. split;[clear -Low E4;lia|]. split;[clear -Gr;lia|exact D].
Qed.
Lemma room34 y P L : y+4*P+16<=L -> y+3*P+12<=L. Proof. lia. Qed.
Theorem seed_V n gr : let k:=level n in 7<=k -> lin3e671_law.rootDate k+4<=lastTurn k -> upperP k+3<=gr<=4*upperP k+12 -> lin3x04_heads.childRootS n gr -> RootFrom n (arriveE k) (seedU k) (seedB k) FV.
Proof.
 intros k K7 Cq Gr (NF & H). refine (not_first n gr 20 _ _ FV K7 Cq NF Gr ltac:(lia) _ (fun y e M=>M)).
 intros U y e Y Hi A. exact (H U y e Y (room34 _ _ _ Hi) A).
Qed.
Theorem seed_1 n gr : let k:=level n in 7<=k -> lin3e671_law.rootDate k+4<=lastTurn k -> upperP k+3<=gr<=4*upperP k+12 -> lin3x52_root.childRootS2 n gr -> RootFrom n (arriveE k) (seedU k) (seedB k) F1.
Proof.
 intros k K7 Cq Gr (NF & H). refine (not_first n gr 20 _ _ F1 K7 Cq NF Gr ltac:(lia) _ (fun y e M=>M)).
 intros U y e Y Hi A. exact (H U y e Y (room34 _ _ _ Hi) A).
Qed.
Theorem seed_F n rc : let k:=level n in 7<=k -> lin3w41_head.childRootF n rc -> RootFrom n (arriveE k) (seedU k) (seedB k) F1.
Proof.
 intros k K7 (NF & Rc & Cq & H). fold k in NF,Rc,Cq,H. refine (not_first n (rc+(upperP k+3)) 21 _ _ F1 K7 Cq NF ltac:(fold k;lia) ltac:(lia) _ (fun y e M=>M)).
 intros U y e Y Hi A. rewrite Nat.add_assoc. exact (H U y e Y Hi A).
Qed.
Theorem first_01 n fr : let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> 12<=C -> C+3<=lastTurn k ->
 C mod 4=0 /\ fr=FE \/ C mod 4=1 /\ fr=FV -> RootFrom n (arriveT k) C (lin3e786_fields.rootBottom k) fr.
Proof.
 intros k C K7 L12 Cq Ph. unfold RootFrom. cbv zeta. fold k C.
 set (q:=lastTurn k). set (P:=upperP k). intros U y e _ Lt Low Hi A. rewrite Nat.sub_diag.
 assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;unfold q;lia).
 destruct (room4 n K7) as (F & EP). fold k P in F,EP.
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F;unfold Pnx;lia). assert (Y3:y+3*P+12<=limit P) by (clear -Hi;lia).
 assert (H:exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt (19+1) (Pnx P) fr y' e' /\ y<=y'<=y+3*P+9 /\
   den (lin3e786_fields.rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf)).
 { destruct Ph as [(M & ->)|(M & ->)];[exact (lin3w39_tight.root_bottom_T0 k U y e K7 L12 M Y4 Y3 A)|exact (lin3w14_head.root_bottom_T k U y e K7 L12 M Y4 Y3 A)]. }
 destruct H as (o & l & e' & y' & Run & Mg & W & D). exists o,l,e',y'. split;[exact Run|].
 split;[exact (lin3i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg)|]. split;[clear -W Low E4;lia|]. split;[clear -W;lia|exact D].
Qed.
End lin3xt3_head.

Module lin3xt3_kid.
(* The child level when row two is unpaid at a date 1, 2 or 3 mod 4: the root's pass and the reading of row two together give the head (kid_head,
   kid_head_occ), for each class of root. *)
(* Size bounds. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation upperP := lin3e223_place.upperP.
Local Notation botMg := lin3f27_link.botMg.
Local Notation RootFrom := lin3xt3_head.RootFrom.
Local Notation arriveE := lin3xt3_head.arriveE.
Local Notation seedU := lin3xt3_head.seedU.
Local Notation seedB := lin3xt3_head.seedB.
Local Notation KidHead := lin3xs4_kid.KidHead.
Local Notation KidHeadO := lin3xs4_kid.KidHeadO.
Local Notation none := (fun _:nat=>0).
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Lemma mg_range v : (22<=21+botMg v<=23)%Z. Proof. pose proof (lin3f27_fold.botMg_bound v). lia. Qed.
(* The head at any stop is the root's pass followed by row two. *)
Theorem kid_head n z fr mg3 fr3 : level n=z+7 -> RootFrom n (arriveE (level n)) (seedU (level n)) (seedB (level n)) fr -> TwoRead n fr mg3 fr3 -> KidHead n none none mg3 fr3.
Proof.
 intros Kz Root Two TD hh cb (C0 & _) Stop. exists (3*upperP (level n)+9). split;[exact (le_n _)|].
 exact (lin3xt3_head.head_two n z TD hh cb _ _ _ fr mg3 fr3 Kz C0 (lin3xt3_head.to_seed n TD hh cb Stop) Root Two).
Qed.
Lemma rc_big P : 3*P+9<=6*P+18. Proof. lia. Qed.
Theorem kid_head_occ n z fr mg3 fr3 : let k:=level n in k=z+7 -> rootDate k+4<=lastTurn k -> RootFrom n (arriveE k) (S (rootDate k)) (lin3x05_one.occBottom k) fr -> TwoRead n fr mg3 fr3 -> KidHeadO n none none mg3 fr3.
Proof.
 intros k Kz Cq Root Two TD hh cb (C0 & _) Stop. assert (Lt:S (rootDate k)<lastTurn k) by (clear -Cq;lia). exists (3*upperP k+9). split;[exact (rc_big (upperP k))|].
 exact (lin3xt3_head.head_two n z TD hh cb _ _ _ fr mg3 fr3 Kz C0 (lin3xt3_head.to_occ n TD hh cb Lt Stop) Root Two).
Qed.
Lemma gr1 P : P+3<=2*P+7<=4*P+12. Proof. lia. Qed.
Lemma gr2 P : P+3<=P+4<=4*P+12. Proof. lia. Qed.
Lemma gr3 P : P+3<=3*P+7<=4*P+12. Proof. lia. Qed.
End lin3xt3_kid.

Module lin3xu1_kid.
(* One stop of the child with a law for each of the three kinds of root: free, occupied, first (StopM). stop_strip: CrossThree in its whole lean range is
   such a stop. *)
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

Definition StopM n hh cb : Prop := let k:=level n in let q:=lastTurn k in
 (rootCase k (rootDate k) -> seedGap k -> KidStop n hh cb) /\ (rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> KidStopO n hh cb) /\ (rootFirst k (rootDate k) -> lin3xs9_kid.StopAny n hh cb).
Theorem stop_strip n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xp0_stop.threeWideP k -> StopM n (hhOf Three q) (cbOf Three (PK k)).
Proof.
 intros k q Ek K4 Pk Wd. assert (K:7<=k) by (clear -Ek;lia). pose proof (sizes_of n Three K) as Sz. split;[|split].
 - intros RC Sg. exact (conj Sz (lin3xt6_kid.kid_strip n z Ek K4 Pk Wd RC Sg)).
 - intros Od Ca Og. split;[exact Sz|]. destruct (lin3xt6_kid.kid_strip_occ n z Ek K4 Pk Wd Od Ca Og) as (Law & Stop). exact (ostop_of_mode n _ _ _ Law Stop).
 - intro Fi. split;[exact Sz|]. destruct (lin3xt6_kid.kid_strip_first n z Ek K4 Pk Wd Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
Qed.

End WidthS.
End lin3xu1_kid.

Module lin3xu6_reg.
(* Pinch and fold together (lin3xt6_reg.RegRoute): the readings and the stop parts of CrossTwo and CrossFour with a lean trail head.
   two_reading_reg: the register leaves in KV; the first saved gap turns it: front FE.  four_reading_reg: front F1.
   two_pass_reg and four_pass_reg give the passes for any rear. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_reg
 lin3xu6_exit.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation onePass := lin3xs4_stop.onePass.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Lemma size_floor n RT M : RegRoute n RT M -> 128<=upperP (S (S n)+2) /\ 64<=rt_w RT /\ rt_w RT<=3*PK (level n)+20 /\ tailSeed (S n)<=7.
Proof.
 intros _. pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(unfold level;lia))) as Big.
 split;[change (S (S n)+2) with (level n);unfold upperP,Pnx,PK;lia|]. split;[exact (proj1 (rt_size RT))|]. split;[exact (proj2 (rt_size RT))|exact (rt_tag RT)].
Qed.
(* The stop parts, for any rear. *)
Lemma guard_two n : 6<=level n -> twoLeanS (level n) -> lin3xm8_site.twoRoom n (lastTurn (level n)).
Proof. intros K (St & _ & Hi). exact (lin3xm8_room.twoRoom_lean n K (lin3xm8_room.lean_roomTwo n K St Hi)). Qed.
Theorem two_site_any n rear c : let k:=level n in let q:=lastTurn k in 6<=k -> twoLeanS k ->
 lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossTwo dst.
Proof.
 intros k q K Tw (Test & Site). pose proof (guard_two n K Tw) as Rm. destruct Tw as (Stop & _). fold k q in Test,Site. fold q in Stop. rewrite Stop in Test,Site.
 exact (lin3xm8_site.tail_two_room n q _ c (lin3e700_space.room_to_cross n K) Test Rm Site).
Qed.
Theorem four_site_any n rear c : let k:=level n in let q:=lastTurn k in 6<=k -> fourLeanS k ->
 lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossFour dst.
Proof.
 intros k q K (Stop & _ & Hi) (Test & Site). fold k q in Test,Site. fold q in Stop,Hi. rewrite Stop in Test,Site.
 exact (lin3v09_site.selected_tail_room n q _ _ c (lin3e700_space.room_to_cross n K) (lin3f01_site.last_room n K) Test
   (lin3v21_four.room_of_lean n K (lin3w24_room.lean_room n K Stop Hi)) Site).
Qed.
Import lin3xt6_three lin3xu6_route.
Theorem two_reading_reg n RT M rear (src:Q*tape) : RegRoute n RT M ->
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in let w:=deadW RT (turnsLeft m (19+4*q)) (S (3+2*(q+2))) in
 6<=k -> twoLeanS k -> gs<>[] -> w+length gs<=lin3e714_train.limit (upperP k) ->
 tailSite n q rear lin3e787_stop.CrossTwo src ->
 exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE (w-1+length gs)) (den rear) dst.
Proof.
 intros RG m k q gs w K7 Tw Ne Lim (h & a & t & g & R & TD & _ & At). pose proof RG as [Er Ex Ld].
 destruct (two_exit_route n RT rear h a t g R (Fb1R m) K7 Tw TD) as (Eh & Et & L). fold k q in Eh,Et,L. fold gs in L.
 rewrite Eh,Et in L,At. fold m in L. fold w in L.
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (mid & Run & e & W' & G' & t' & Qe & Rest). clear L.
 destruct (size_floor n RT M RG) as (P0 & W1 & _ & Tg0). fold m in P0,Tg0.
 destruct (lin3e715_saved.saved_gaps k q K7) as (_ & Tg). fold gs in Tg.
 pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as Big.
 pose proof (lin3x04_stop.turns_any6 n (k-6) (19+4*q) ltac:(fold k;clear -K7;lia) ltac:(fold k q;clear;lia)) as U4. cbv zeta in U4. fold m in U4.
 assert (Mu4:4*(PK k+3)<=turnsLeft m (19+4*q)*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Q64:64<=w).
 { unfold w,deadW. fold k m. change (lin3h94_tail.tailSeedO false m) with (tailSeed m). rewrite Ex. clear -W1 Tg0 Mu4 U4. lia. }
 assert (Pa:lin3i03_front.passedM (M (Fb1R m)) m false w 3 (trailRuns gs rear) mid).
 { exists e,W',G',t'. split;[|exact Rest]. unfold lin3h96_walk.deadR. change (S m+2) with k. unfold deadP in Qe. fold k m in Qe. rewrite Er,Ex in Qe. exact Qe. }
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct gs as [|g0 gs'] eqn:Eg;[exfalso;exact (Ne eq_refl)|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (lin3i08_root.met_turn _ m w g0 gs' rear mid P0 Tg1 Q64 ltac:(clear -Lim;lia) Pa) as (d1 & R1 & Pa1).
 destruct (lin3i08_root.met_gaps _ m w gs' rear d1 P0 Tg2 Q64 ltac:(clear -Lim;lia) Pa1) as (d2 & R2 & Pa2).
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
 replace (w-1+S (length gs')) with (w+length gs') by (clear -Q64;lia). exact Pa2.
Qed.
Theorem four_reading_reg n RT M rear (src:Q*tape) : RegRoute n RT M ->
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in let w:=wordW RT (turnsLeft m (21+4*q)) (S (S (3+2*(q+2)))) in
 6<=k -> fourLeanS k -> w+length gs+1<=lin3e714_train.limit (upperP k) ->
 tailSite n q rear lin3e787_stop.CrossFour src ->
 exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (w+length gs)) (den rear) dst.
Proof.
 intros RG m k q gs w K7 Tw Lim (h & a & t & g & R & TD & _ & At). pose proof RG as [Er Ex Ld].
 destruct (four_exit_route n RT rear h a t g R (Fb1R m) K7 Tw TD) as (Eh & Et & L). fold k q in Eh,Et,L. fold gs in L.
 rewrite Eh,Et in L,At. fold m in L. fold w in L.
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (mid & Run & e & W' & G' & t' & Qe & Rest). clear L.
 destruct (size_floor n RT M RG) as (P0 & W1 & _ & Tg0). fold m in P0,Tg0.
 destruct (lin3e715_saved.saved_gaps k q K7) as (_ & Tg). fold gs in Tg.
 assert (Q64:64<=w).
 { unfold w,wordW. fold k m. change (lin3h94_tail.tailSeedO false m) with (tailSeed m). clear -W1 Tg0. unfold PK. lia. }
 assert (En:metAt (M (Fb1R m)) m (lin3v04_pass.mergedR (p4 (upperP (S m+2))) false w 3) (den (trailRuns gs rear)) mid).
 { exists e,W',G',t'. split;[|exact Rest]. unfold lin3v04_pass.mergedR. change (S m+2) with k. unfold wordP in Qe. fold k m in Qe. rewrite Er,Ex in Qe. exact Qe. }
 unfold lin3v04_pass.mergedR in En.
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct (lin3i47_metfront.met_entered_any _ m true w 3 _ _ mid P0 Tg Q64 ltac:(clear -Lim;lia) (or_introl eq_refl) En) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Theorem two_pass_reg n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in let w:=deadW RT (turnsLeft (S n) (19+4*q)) (S (3+2*(q+2)))-1 in
 k=z+7 -> twoLeanS k -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.FE w (18+4*q+1) -> onePass n (M (Fb1R (S n))) lin3f27_link.FE w.
Proof.
 intros RG k q w Kz Tw Sz. assert (K:6<=k) by (clear - Kz;lia). pose proof Tw as (Stop & _). fold q in Stop.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 destruct (lin3xm8_facts.two_facts n z Kz Stop) as (_ & _ & _ & _ & _ & Lq). fold k q in Lq.
 assert (Rm:w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 unfold onePass. cbv zeta. fold k q. intros rear c Site. rewrite <-Len in Rm,Lq|-*.
 destruct (two_site_any n rear c K Tw Site) as (c1 & R0 & Ts).
 destruct (two_reading_reg n RT M rear c1 RG K Tw ltac:(fold k q;intro E;rewrite E in Lq;cbn [length] in Lq;clear -Lq;lia) ltac:(clear -Rm;fold k q;unfold w in Rm;lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem four_pass_reg n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in let w:=wordW RT (turnsLeft (S n) (21+4*q)) (S (S (3+2*(q+2)))) in
 k=z+7 -> fourLeanS k -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.F1 w (18+4*q+3) -> onePass n (M (Fb1R (S n))) lin3f27_link.F1 w.
Proof.
 intros RG k q w Kz Tw Sz. assert (K:6<=k) by (clear - Kz;lia).
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Rm:w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 unfold onePass. cbv zeta. fold k q. intros rear c Site. rewrite <-Len in Rm|-*.
 destruct (four_site_any n rear c K Tw Site) as (c1 & R0 & Ts).
 destruct (four_reading_reg n RT M rear c1 RG K Tw ltac:(clear -Rm;fold k q;unfold w in Rm;lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
End lin3xu6_reg.

Module lin3xu6_kid.
(* pair site to trail, any rear *)
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3xt6_core lin3xt6_route
 lin3xu6_exit lin3xu6_reg.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Lemma kid_site n mode rear c : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 ->
 (forall c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst) ->
 lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,lin3f01_site.tailData n q rear mode h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros k q K Four Law Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (Law c Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Import lin3xt6_three lin3xu6_route.
Theorem two_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> twoLeanS k -> lin3x04_exits.trailExit n CrossTwo (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Tw. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 destruct (two_exit_route n (route_kid n K7 Ev Lc) rear h a t g R Fb (PeanoNat.Nat.lt_le_incl _ _ K7) Tw TD) as (Eh & Et & L). fold k q in Eh,Et,L.
 split;[exact Eh|].
 change (kidLand n Fb h a t g R (deadP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) h) t 3) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 assert (W:deadW (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) h) t=lin3e705_end.turnsLeft (S n) h*(PK k+3)+(2*PK k+4)+t+2).
 { unfold deadW,route_kid. cbn [rt_w rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold deadP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XV,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Et. clear - Cs Room2. lia.
Qed.
Theorem four_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> fourLeanS k -> lin3x04_exits.trailExit n CrossFour (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Tw. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 destruct (four_exit_route n (route_kid n K7 Ev Lc) rear h a t g R Fb (PeanoNat.Nat.lt_le_incl _ _ K7) Tw TD) as (Eh & Et & L). fold k q in Eh,Et,L.
 split;[exact Eh|].
 change (kidLand n Fb h a t g R (wordP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) h) t 3) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 assert (W:wordW (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) h) t=lin3e705_end.turnsLeft (S n) h*(PK k+3)+(4*PK k+9)+t+1).
 { unfold wordW,route_kid. cbn [rt_w rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold wordP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Et. clear - Cs Room2. lia.
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Lemma K7k : 7<=k. Proof. clear -Ek. lia. Qed.
Section Mode.
Variables (mode:lin3e787_stop.stopKind) (hh cb:nat).
Hypothesis Ex : lin3x04_exits.trailExit n mode hh cb.
Hypothesis Law : forall rear c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst.
Hypothesis U4 : 4<=lin3e705_end.turnsLeft (S n) hh.
Hypothesis Cb : cb<=4*PK k+9.
Lemma law_free : lin3x04_site.siteLaw n mode.
Proof. intros U c Site. exact (kid_site n mode _ c K7k K4 (Law _) (lin3xs4_stop.site_ordinary n U c Site)). Qed.
Lemma law_occ : lin3x05_child.siteLawO n mode.
Proof. intros U c Site. exact (kid_site n mode _ c K7k K4 (Law _) (lin3xs4_stop.site_occupied n U c Site)). Qed.
Lemma free_stop : rootCase k (rootDate k) -> seedGap k -> exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD hh cb.
Proof.
 intros RC Sg. exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) mode). split;[exact law_free|].
 exact (lin3w37_stop.stop_of_mode n mode _ _ (lin3x04_stop.stop_of_exit n _ _ _ K7k Cb (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7k) Pk) RC Sg Ex U4)).
Qed.
Lemma first_stop : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n mode /\ lin3w14_stop.childStopT n mode hh cb.
Proof. intro Fi. split;[exact law_free|]. exact (lin3w14_stop.stopT_of_exit n _ _ _ K7k Cb (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7k) Pk) Fi Ex U4). Qed.
Lemma occ_stop : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n mode /\ lin3x05_child.childStopO n mode hh cb.
Proof. intros Odd Ca Og. split;[exact law_occ|]. exact (lin3x05_child.stop_of_exitO n _ _ _ K7k Cb (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7k) Pk) Odd Ca Og Ex U4). Qed.
End Mode.
Section Two.
Hypothesis Tw : twoLeanS k.
Lemma two_turns : 4<=lin3e705_end.turnsLeft (S n) (19+4*q).
Proof. exact (lin3x04_stop.turns_any n z (19+4*q) Ek ltac:(fold k q;clear;lia)). Qed.
Lemma two_cb : 2*PK k+4<=4*PK k+9. Proof. clear. lia. Qed.
Theorem kid_two : rootCase k (rootDate k) -> seedGap k -> exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (19+4*q) (2*PK k+4).
Proof. exact (free_stop CrossTwo _ _ (two_exit_kid n K7k K4 Tw) (fun rear c0=>two_site_any n rear c0 (PeanoNat.Nat.lt_le_incl _ _ K7k) Tw) two_turns two_cb). Qed.
Theorem kid_two_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossTwo /\ lin3w14_stop.childStopT n CrossTwo (19+4*q) (2*PK k+4).
Proof. exact (first_stop CrossTwo _ _ (two_exit_kid n K7k K4 Tw) (fun rear c0=>two_site_any n rear c0 (PeanoNat.Nat.lt_le_incl _ _ K7k) Tw) two_turns two_cb). Qed.
Theorem kid_two_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n CrossTwo /\ lin3x05_child.childStopO n CrossTwo (19+4*q) (2*PK k+4).
Proof. exact (occ_stop CrossTwo _ _ (two_exit_kid n K7k K4 Tw) (fun rear c0=>two_site_any n rear c0 (PeanoNat.Nat.lt_le_incl _ _ K7k) Tw) two_turns two_cb). Qed.
Theorem kid_two_part : rootCase k (rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)).
Proof. intros RC Sg. split;[exact (lin3xs4_kid.sizes_of n _ K7k)|exact (kid_two RC Sg)]. Qed.
Theorem kid_two_partO : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3xs4_kid.KidStopO n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)).
Proof. intros Odd Ca Og. destruct (kid_two_occ Odd Ca Og) as (A & B). split;[exact (lin3xs4_kid.sizes_of n _ K7k)|exact (lin3xs4_kid.ostop_of_mode n _ _ _ A B)]. Qed.
End Two.
Section Four.
Hypothesis Tw : fourLeanS k.
Lemma four_turns : 4<=lin3e705_end.turnsLeft (S n) (21+4*q).
Proof. pose proof (lin3w24_fold.turns_four3 n z Ek) as U. unfold lin3v16_four.uFour in U. fold k q in U. replace (18+4*q+3) with (21+4*q) in U by (clear;lia). exact U. Qed.
Lemma four_cb : 4*PK k+9<=4*PK k+9. Proof. clear. lia. Qed.
Theorem kid_four : rootCase k (rootDate k) -> seedGap k -> exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (21+4*q) (4*PK k+9).
Proof. exact (free_stop CrossFour _ _ (four_exit_kid n K7k K4 Tw) (fun rear c0=>four_site_any n rear c0 (PeanoNat.Nat.lt_le_incl _ _ K7k) Tw) four_turns four_cb). Qed.
Theorem kid_four_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossFour /\ lin3w14_stop.childStopT n CrossFour (21+4*q) (4*PK k+9).
Proof. exact (first_stop CrossFour _ _ (four_exit_kid n K7k K4 Tw) (fun rear c0=>four_site_any n rear c0 (PeanoNat.Nat.lt_le_incl _ _ K7k) Tw) four_turns four_cb). Qed.
Theorem kid_four_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n CrossFour /\ lin3x05_child.childStopO n CrossFour (21+4*q) (4*PK k+9).
Proof. exact (occ_stop CrossFour _ _ (four_exit_kid n K7k K4 Tw) (fun rear c0=>four_site_any n rear c0 (PeanoNat.Nat.lt_le_incl _ _ K7k) Tw) four_turns four_cb). Qed.
Theorem kid_four_part : rootCase k (rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof. intros RC Sg. split;[exact (lin3xs4_kid.sizes_of n _ K7k)|exact (kid_four RC Sg)]. Qed.
Theorem kid_four_partO : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3xs4_kid.KidStopO n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof. intros Odd Ca Og. destruct (kid_four_occ Odd Ca Og) as (A & B). split;[exact (lin3xs4_kid.sizes_of n _ K7k)|exact (lin3xs4_kid.ostop_of_mode n _ _ _ A B)]. Qed.
End Four.
End Stop.
End lin3xu6_kid.

Module lin3ya5_kstop.
(* From an exit behind the child to the child stop, for the three roots, the size read at any head hh.
   trailExitS is lin3x48_gstop.trailExitG without its clause h=hh, so a trail of 22+4q pairs (the fourth merge) may state its size at 21+4q, inside
   `sizes`. free_of_exit, occ_of_exit, first_of_exit : the stop at a free, an occupied and a First root. *)
Import lin3e669_origin lin3e41_tow lin3r_rules lin3e9_unit lin3e91_chain lin3e107_cfold lin3f01_site lin3f10_guard lin3e719_rewind lin3e756_wide
 lin3f29_tail lin3f30_ten lin3e584_row lin3e786_test lin3e729_caller lin3e663_drift lin3e663_rate lin3f27_fold lin3f40_gap lin3e626_kind lin3e112_cls
 lin3f02_site lin3f28_entry lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3f31_ten
 lin3f85_top lin3i30_top lin3v17_cstep lin3e221_loop lin3e83_law lin3e787_stop lin3e699_pin lin3f01_guard lin3e696_law lin3f18_sweep lin3x04_exits
 lin3e257_measured lin3e259_index lin3b2_rle lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e699_guard
 lin3e706_single lin3e706_join lin3e112_join lin3e714_reserve lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3e707_token lin3e786_fields
 lin3e715_saved lin3e38_lvl lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3f17_row lin3e93_sweep lin3e20_zone
 lin3e786_switch lin3e695_law lin3e705_end lin3e659_bound lin3e716_iter lin3e653_start lin3f40_pay lin3f27_link lin3v19_hbot lin3x04_pass lin3w14_stop
 lin3x48_gstop.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e27_geo.lam2 initialUpper p4 lin3e111_marg.BQ lin3f01_enter.trailIndex lin3f01_trail.headFits measured lin3e786_switch.secondOut
 previousGaps rootBottom rearAfter horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt
 lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Definition trailExitS n (TD:lin3x48_gstop.tdT) (hh cb:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear h a t g R Fb,
  TD rear h a t g R -> (L6K k<=g)%N ->
  exists e w c x obj len,
   lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ exitAt x 18 (p4 (upperP k)) w c e /\ (c=3 \/ x=XK /\ c=5) /\
   turnsLeft (S n) hh*(PK k+3)+cb+1<=w<=turnsLeft (S n) hh*(PK k+3)+cb+2+P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
    =obj (den (trailRuns (previousGaps k q) rear) 0inf).
Lemma exit_plain n TD hh cb : lin3x48_gstop.trailExitG n TD hh cb -> trailExitS n TD hh cb.
Proof.
 intros H rear h a t g R Fb Td Pay. destruct (H rear h a t g R Fb Td Pay) as (E & X). subst h. exact X.
Qed.
Theorem free_of_exit n (TD:lin3x48_gstop.tdT) hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 trailExitS n TD hh cb -> 4<=turnsLeft (S n) hh ->
 lin3w37_stop.childStopX n (fun U=>TD (lin3e787_visit.lastRear (level n) U)) hh cb.
Proof.
 intros k q K7 C0 Lm Choice Gap Ex U4 U h a t g R Fb u m base Seed Td Pay. destruct (Ex _ h a t g R Fb Td Pay) as (e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 pose proof (lin3x04_seed.seed_sweep_pos k U u m base K7 Lm Choice Gap Seed) as Sw. split;[exact (proj1 Sw)|]. split;[exact (proj1 (proj2 Sw))|].
 refine (lin3zg_exit.exit_sweep n u m hh cb _ base _ o1 l1 e0 w c x _ K7 C0 Lm U4 Sw _ Run Mg Cc Sz I). unfold lastRear. rewrite Seed. reflexivity.
Qed.
Local Notation occGap := lin3x05_child.occGap.
Theorem occ_of_exit n (TD:lin3x48_gstop.tdT) hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP (lowD k 3)))%Z -> occGap k ->
 trailExitS n TD hh cb -> 4<=turnsLeft (S n) hh ->
 lin3ex4_ostop.childStopOX n (fun U=>TD (lin3x05_site.occRear (level n) U)) hh cb.
Proof.
 intros k q K7 C0 Lm Odd XA Gap Ex U4 U h a t g R Fb Td Pay. destruct (Ex _ h a t g R Fb Td Pay) as (e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 exact (lin3zg_exit.exit_sweep n _ _ hh cb _ _ _ o1 l1 e0 w c x _ K7 C0 Lm U4 (conj (Nat.le_succ_diag_r _) (lin3x05_child.occ_sweep k K7 Lm Odd XA Gap)) eq_refl Run Mg Cc Sz I).
Qed.
Theorem first_of_exit n (TD:tdT) hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k (lin3e671_law.rootDate k) ->
 trailExitS n TD hh cb -> 4<=turnsLeft (S n) hh ->
 lin3xs9_part.stopAny n (fun U=>TD (lin3e787_visit.lastRear (level n) U)) hh cb.
Proof.
 intros k q K7 C0 Lm First Ex U4 U h a t g R Fb TD0 Pay. destruct (Ex _ h a t g R Fb TD0 Pay) as (e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 exact (exit_tight n U hh cb _ o1 l1 e0 w c x _ K7 C0 Lm First U4 Run Mg Cc Sz I).
Qed.
End lin3ya5_kstop.

Module lin3ya4_rear0.
(* The child's stop over any rear and any root row.
   RootSweep k u m : the root row can be read backwards from the turn q down to the date u, where the marker is m (and from q+1, when marker 0 is still there).  This is all a stop asks of the root.
   RearLaw / RearRead / RearStop : the walk from the site to the child, and the child's pass over the older pairs and the root row, for a rear rearAfter d r u m (S (q-u)) B with B free. read_lift : the reading behind the switched MergeFour stop.   sweep_miss : the root behind the shorter child (date S C, odd C, early). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap
 lin3e700_space lin3e91_chain lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3f02_site lin3e112_join
 lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3e716_rear
 lin3e715_saved lin3f16_older lin3f17_row lin3e93_sweep lin3v19_hbot lin3x04_pass lin3ex4_ostop lin3xs4_ostop.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation tdT := lin3x48_gstop.tdT.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter lin3e653_start.horizonX previousGaps lastTurn
 lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Definition RootSweep k u m : Prop := let q:=lastTurn k in rootDate k<=u /\ u<q /\ m<=P0K k /\ lin3e719_rewind.sweepable k u m (S (q-u)) /\
 (0<wideMarker (lowD k 3) (due k 0) (S q) -> lin3e719_rewind.sweepable k u m (S (S q-u))).
Definition rearOf k u m B := lin3e716_iter.rearAfter (lowD k 3) (due k 0) u m (S (lastTurn k-u)) B.
Definition RearLaw n (TD:tdT) : Prop := forall rear c,lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->+ dst /\ exists h a t g R,TD rear h a t g R /\ (L6K (level n)<=g)%N /\
 lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (tailSeed (S n)+1) (trlG (level n) g (finalPlan n h)) (rearRuns n h a t g R) dst.
Definition RearRead n (TD:tdT) u m (hh c0:nat) : Prop := let k:=level n in let q:=lastTurn k in let P:=upperP k in
 forall B h a t g R Fb,TD (rearOf k u m B) h a t g R -> (L6K k<=g)%N ->
  exists e y obj len,lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft (S n) hh*(PK k+3)+S (q-u)*(P+3)+c0<=y /\ y<=turnsLeft (S n) hh*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den B 0inf).
Definition RearStop n hh cb : Prop := lin3xs4_kid.sizes n hh cb /\ exists TD,RearLaw n TD /\ forall u m,RootSweep (level n) u m -> RearRead n TD u m hh cb.
(* the tail of the switched and full MergeFour stops: one gap of the root row put back *)
Definition putTail n : tdT := fun rear h a t g R => let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in
 h=tailPairs q /\ a=tailBase k q /\ t=tailWait q /\ (Z.of_N g<=64*p4 (upperP k))%Z /\ R=trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear d r (S q) (wideMarker d r q) rear).
Theorem sweep_miss k : 7<=k -> 0<wideMarker (lowD k 3) (due k 0) (lastTurn k) -> rootDate k mod 2=1 -> lin3xe4_stop.early k -> lin3x05_child.occGap k -> RootSweep k (S (rootDate k)) (lin3e259_index.markerAt 2 (S (rootDate k))).
Proof.
 intros K Lm Odd Ea Gap. set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=lowD k 3) in *. set (r:=due k 0) in *.
 destruct (lin3xe4_stop.miss_sweep k K Lm Odd Ea Gap) as (Cq & Mb & Sw). fold C d r q in Cq,Mb,Sw.
 split;[fold C;lia|]. split;[exact Cq|]. split;[exact Mb|]. split;[exact Sw|]. fold q d r. intro Ln.
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C (PeanoNat.Nat.lt_le_incl _ _ K) F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d r in V.
 replace (S q-S C) with (S (q-S C)) by lia.
 intros a J. destruct (Nat.eq_dec a (S (q-S C))) as [E|E];[|exact (Sw a ltac:((clear - C E J q; lia)))].
 subst a. pose proof (Ready (S (q-S C))) as Kp. cbv zeta. fold d r. cbn [lin3e716_iter.savedCount] in *.
 replace (S C+S (q-S C)) with (S q) in * by lia. replace (S C+(q-S C)) with q in * by lia.
 split;[exact Ln|]. split;[|split;[exact Kp|exact (lin3e718_law.previous_valid k q (PeanoNat.Nat.lt_le_incl _ _ K))]].
 destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
 pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
 change (lin3e663_rate.retreat 0) with 17 in Dn. lia.
Qed.
Theorem read_lift n z u m :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) ->
 0<wideMarker (lowD k 3) (due k 0) (S q) -> RootSweep k u m -> RearRead n (putTail n) u m (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 W Rm U4 Ln (Root & Lt & Mb & _ & Sw0). assert (K7:7<=k) by lia. intros base h a t g R Fb (-> & -> & -> & Cap & ->) Pay.
 destruct (lin3w41_series.lift_series n q g (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (Ser & _ & Sm & _).
 exact (lin3w37_stop.lift_read n u m base g Fb K7 K4 Rm U4 Ln Root Lt Mb (Sw0 Ln) Ser Sm Pay Cap).
Qed.
End lin3ya4_rear0.

Module lin3ya4_rear1.
(* From an exit of the trail to the child's reading, over any root row that can be swept (lin3ya4_rear0.RootSweep). The root's date and marker are variables; lin3ya5_kstop.occ_of_exit is the case of the occupied root. *)
Import lin3e669_origin lin3e41_tow lin3r_rules lin3e9_unit lin3e91_chain lin3e107_cfold lin3f01_site lin3f10_guard lin3e719_rewind lin3e756_wide
 lin3f29_tail lin3f30_ten lin3e584_row lin3e786_test lin3e729_caller lin3e663_drift lin3e663_rate lin3f27_fold lin3f40_gap lin3e626_kind lin3e112_cls
 lin3f02_site lin3f28_entry lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3f31_ten
 lin3f85_top lin3i30_top lin3v17_cstep lin3e221_loop lin3e83_law lin3e787_stop lin3e699_pin lin3f01_guard lin3e696_law lin3f18_sweep lin3x04_exits
 lin3e257_measured lin3e259_index lin3b2_rle lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e699_guard
 lin3e706_single lin3e706_join lin3e112_join lin3e714_reserve lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3e707_token lin3e786_fields
 lin3e715_saved lin3e38_lvl lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3f17_row lin3e93_sweep lin3e20_zone
 lin3e786_switch lin3e695_law lin3e705_end lin3e659_bound lin3e716_iter lin3e653_start lin3f40_pay lin3f27_link lin3v19_hbot lin3x04_pass lin3w14_stop
 lin3x48_gstop.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2 initialUpper p4 lin3e111_marg.BQ lin3f01_enter.trailIndex lin3f01_trail.headFits measured lin3e786_switch.secondOut
 previousGaps rootBottom rearAfter horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt
 lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Theorem read_exit n TD hh cb u m :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3ya5_kstop.trailExitS n TD hh cb -> 4<=turnsLeft (S n) hh -> lin3ya4_rear0.RootSweep k u m -> lin3ya4_rear0.RearRead n TD u m hh cb.
Proof.
 intros k q K7 C0 Lm Ex U4 (Root & Lt & Mb & Sw & _) B h a t g R Fb Td Pay. destruct (Ex _ h a t g R Fb Td Pay) as (e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 exact (lin3zg_exit.exit_sweep n u m hh cb _ B _ o1 l1 e0 w c x _ K7 C0 Lm U4 (conj Root (conj Lt (conj Mb Sw))) eq_refl Run Mg Cc Sz I).
Qed.
End lin3ya4_rear1.

Module lin3ya4_car3.
(* The first root read over any bottom (what stands above the root row need not be an ordinary row two).
   lawB BB f k rb : the root's rear BB U is read by the child's register, exit front f, for every U. first_read : the slot of a First root
   (lin3xi2_seed.bottomB), any residue of C mod 4: fronts FE, FV, F1, F1. sweep_first : lin3ya4_rear0.RootSweep at date C with the marker of date C, at a
   First root with the seed gap (lin3f18_sweep.seedGap). *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e786_switch lin3e136_foldv lin3e131_foldw lin3f10_guard lin3f23_slots lin3f23_read lin3f23_bottom
 lin3f80_f23_bottom lin3e93_sweep lin3e223_place lin3e671_law lin3e668_law lin3e716_fields lin3e786_fields lin3e35_kap lin3e38_lvl lin3e41_tow
 lin3e714_train lin3e720_land lin3e695_law.
Local Open Scope nat_scope.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition lawB (BB:list run->list run) (f:lin3f27_link.front) k rb : Prop := let P:=upperP k in
 forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> frontAt 19 P FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx P) f y' e' /\ y<=y'<=y+rb /\ den (BB U) 0inf=obj (den U 0inf).
Section Two.
(* lin3f80_f23_bottom.second_bottom with secondOut replaced by any U *)
Local Opaque lin3h15_e505_pay.exitPay lin3e549_second.normalGap lin3e27_merge.OGc lin3e9_unit.KR finalCall lin3e557_fields.rootAge
 lin3e288_reserve.save largeGap lin3e720_law.merged lin3e720_land.slots.
Theorem second_bottomB r X k U q s :
 let C:=rootDate k in let P:=upperP k in let p:=2*P+3 in
 lin3f10_guard.rOK r -> lin3f10_guard.rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=2 ->
 Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 lin3e714_reserve.margin r X lin3e93_sweep.KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  lin3e714_reserve.margin (r+2) (lin3e93_sweep.p4 (Pnx P)) lin3e93_sweep.K1 1 (q+p+3) 3 e /\
  den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P p R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 assert (Q1:q<=limit (2*P+1)) by (unfold p in Lim;lia).
 assert (Q2:S q+p<=limit (2*P+1)) by (unfold p in *;lia).
 destruct (second_facts k C q K F L12 H Q1) as (R & L & Gb & Gr & Pr & Rs).
 fold u P in Gb,Gr,Pr,Rs.
 destruct (merged_word P _ (S q+p) R L Pr Rs Q2) as (Chk & Gp & Rn).
 fold p in Chk,Gp,Rn.
 destruct (large_word r X P q s _ _ R0 R2 X0 L Q Lim Gb Gr Chk Gp A) as (a & e & Mk & It & End).
 fold p in End. rewrite Rn in End.
 assert (Mk':vitemV s (VW (WM (largeGap k u)))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[exact End|].
 unfold lin3xi2_seed.bottomB. cbv zeta. fold C. rewrite (second_phase k C ltac:(lia) L12 H). fold u.
 unfold originalRear. fold P. cbn [runsA]. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
End Two.
Lemma bottom_slot k B : lin3xi2_seed.bottomB k B=lin3e729_slots.slotRuns (upperP k) (slots k (rootDate k)) B.
Proof. unfold lin3xi2_seed.bottomB,originalRear,lin3e729_slots.slotRuns. cbv zeta. destruct (slots k (rootDate k)) as [[[a G] x] b]. reflexivity. Qed.
Theorem first_read k : 7<=k -> 12<=rootDate k -> exists f,lawB (lin3xi2_seed.bottomB k) f k (3*upperP k+9).
Proof.
 intros K C12. pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=upperP k) in L976.
 assert (Sl:forall f,lin3f54_fee.botGuard2 (upperP k) FE (slots k (rootDate k)) -> lin3f27_link.botMg (slots k (rootDate k))=1%Z -> lin3f27_link.botFront FE (slots k (rootDate k))=f -> lawB (lin3xi2_seed.bottomB k) f k (3*upperP k+9)).
 { intros f Bg Mg Fr. unfold lawB. cbv zeta. intros U y e Y Lim A.
   destruct (lin3f80_f54_fee.bottom_link2 19 (upperP k) FE _ y e ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) ltac:(lia) Bg
     (lin3f31_ten.botRoom_weak (upperP k) (slots k (rootDate k)) (y-Z.to_nat (19-536870912)) ltac:(lia)) ltac:(lia) A) as (o & l & e' & y' & Run & M & W & D).
   rewrite Mg,Fr in M. exists o,l,e',y'. split;[exact Run|]. split;[exact (lin3i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) M)|].
   split;[lia|]. rewrite bottom_slot. exact (D U). }
 assert (M4:rootDate k mod 4=0 \/ rootDate k mod 4=1 \/ rootDate k mod 4=2 \/ rootDate k mod 4=3) by (pose proof (Nat.mod_upper_bound (rootDate k) 4 ltac:(lia));lia).
 destruct M4 as [M|[M|[M|M]]].
 - destruct (lin3v22_root.root_guard_zero2 k _ K F C12 M) as (Bg & Mg & Fr). exists FE. exact (Sl _ Bg Mg Fr).
 - destruct (lin3v22_root.root_guard_one2 k _ K F C12 M) as (Bg & Mg & Fr). exists FV. exact (Sl _ Bg Mg Fr).
 - exists F1. unfold lawB. cbv zeta. intros U y e Y Lim A. unfold Pnx in Y.
   assert (L2:y+(2*upperP k+3)+1<=limit (2*upperP k+1)) by (unfold limit in *;rewrite Nat.pow_2_r in *;nia).
   destruct (second_bottomB 19 (lin3e93_sweep.p4 (upperP k)) k U y e ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) (lin3f27_link.p4_nonneg _) K C12 M ltac:(lia) L2 A) as (o & l & e' & Run & Mg & D).
   exists o,l,e',(y+(2*upperP k+3)+3). split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
 - exists F1. unfold lawB. cbv zeta. intros U y e Y Lim A.
   destruct (lin3xq3_root.third_bottomB 19 (lin3e93_sweep.p4 (upperP k)) k U y e ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) (lin3f27_link.p4_nonneg _) K C12 M ltac:(lia) ltac:(lia) A) as (o & l & e' & Run & Mg & D).
   exists o,l,e',(y+3*upperP k+7). split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
Qed.
Theorem sweep_first k : 7<=k -> (64<=lin3e83_law.pK k)%Z -> lin3e695_law.rootFirst k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3ya4_rear0.RootSweep k (rootDate k) (mk2 (rootDate k)).
Proof.
 intros K Pk First Sg. pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm.
 assert (Sd:exists b,lin3e787_seed.seedAt k []=(rootDate k,mk2 (rootDate k),b)).
 { unfold lin3e787_seed.seedAt. cbv zeta. destruct (lin3e787_seed.first_dec k (rootDate k)) as [_|N];[eexists;reflexivity|contradiction]. }
 destruct Sd as (b & Sd). destruct (lin3x04_seed.seed_sweep_pos k [] _ _ b K Lm (or_introl First) Sg Sd) as (A & B & D & E).
 split;[exact A|]. split;[exact B|]. split;[exact D|]. split;[exact E|]. intro Ln.
 destruct (lin3w37_seed.seed_sweep_next k [] _ _ b K Ln (or_introl First) Sg Sd) as (_ & _ & _ & _ & H & _). exact H.
Qed.
End lin3ya4_car3.
