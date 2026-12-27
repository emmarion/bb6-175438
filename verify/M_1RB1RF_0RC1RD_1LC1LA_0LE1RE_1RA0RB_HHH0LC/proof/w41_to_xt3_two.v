(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget
 e26_to_e485_digits e30_to_e40_chk e313_to_e593_input e33_to_e115_p10 e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e437_to_e566_core
 e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e51_to_e93_frz e549_to_i12_two
 e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e708_to_x04_series e714_to_x04_gap
 e715_to_v19_ctwo e725_space_to_space e734_to_x03_tape e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e786_to_v10_fold
 e84_to_e714_step ex1_to_ya1_cond ex4_to_xf1_pass f02_to_zq_fold f14_to_v07_marg f14_to_v16_word f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop
 f56_to_xe5_cut i04_to_v06_grow i12_to_w12_guards i24_to_x05_three v04_band_to_bsite v15_to_x01_empty v18_to_xf4_cut v19_to_w37_seed v23_to_x04_dec
 w14_to_w14_head w41_to_xt7_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w41_root.
Import lin3e51_sweepv lin3e111_int lin3e257_measured lin3e259_index lin3e35_hcr lin3e718_object lin3f23_read lin3b2_rle lin3e17_val lin3e20_zone
 lin3e525_tick lin3e671_law lin3e0_fastphi lin3e223_place lin3e707_train lin3f10_guard lin3e714_reserve lin3e504_hist lin3e714_train lin3e695_law
 lin3e696_last lin3e716_rear lin3e786_fields lin3e786_switch lin3e105_skel lin3e729_slots lin3e93_sweep lin3f27_link lin3e714_step lin3e707_cost.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits
 lin3e699_pin.measured lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom
 lin3e716_iter.rearAfter lin3e653_start.horizonX p4 lin3e111_marg.BQ.
Lemma bottom_pairV0 mg P y g q s :
 lin3f10_guard.rOK mg -> 128<=P -> lin3h97_link.pairOK P y g -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin mg (p4 P) KV 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ margin (mg+1) (p4 (Pnx P)) K1 1 (q+3*P+6) 3 e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (R:(1<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 pose proof (big_price P L) as Y0.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E. lia. }
 destruct G as [Ga Gb].
 pose proof (lin3e707_cost.small_cost P q L ltac:(unfold limit in Lim;lia)) as S1.
 destruct (lin3i05_turn.turn_v mg (p4 P) 0 q s (sixGap P) R0 ltac:(clear - Y0;lia) Q64 H ltac:(clear - Ga S1;lia) ltac:(clear - Gb;lia)) as (b0 & E0 & V0).
 unfold sixGap in V0. rewrite six_res in V0. fold (sixGap P) in E0.
 destruct (lin3e714_train.scale_six mg P KE 0 P ltac:(lia) L ltac:(discriminate) (le_n _) q b0 ltac:(lia) ltac:(lia) V0) as (a & Tr0 & Va).
 assert (Tr:vtrain s (sixGap P::dtsN P)=Some a) by (cbn [vtrain];rewrite E0;exact Tr0).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as V1.
 pose proof (lin3e707_cost.small_cost P (q+P) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;(clear - L;lia)).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Bp.
 destruct (lin3e714_step.bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P) a y KV 0 (3+(q+P)) ltac:(lia)
   ltac:(lia) Bp ltac:(lia) ltac:(discriminate) V1 ltac:(lia) ltac:(lia) eq_refl) as (b & O & F).
 rewrite Yr in F. replace (3+(q+P)) with (q+P+3) in F by lia.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:lin3e723_train.wideEnough P (q+P+3)) by (unfold lin3e723_train.wideEnough;lia).
 destruct (lin3i24_pair.word_plain (mg+1) P (q+P+3) b g ltac:(lia) Ch WE ltac:(lia) Pb F) as (e & X & K).
 rewrite Rb in K.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O') (lin3f79_base.vobjXC_okL _ _ _ X))|].
 split;[replace (q+3*P+6) with (q+P+3+2*P+3) by lia;exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),lin3h97_link.frozen_view. reflexivity.
Qed.
Theorem extra_bottom3 k U y e :
 let C:=lin3e671_law.rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=lin3e259_index.markerAt 2 C in
 let P:=upperP k in
 7<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 12<=C -> C mod 4=3 ->
 Pnx P+36<=y -> y+4*P+16<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) K1 1 (y+4*P+10) 3 e' /\
  den (lin3e716_rear.paidRear d r C j (lin3e786_fields.rootBottom k U)) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C d r j P K NF Fu L12 M Y Lim A.
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 destruct (lin3i24_root.third_facts k C (PeanoNat.Nat.lt_le_incl _ _ K) F L12 M) as (L & Pair). fold P in Pair.
 destruct (lin3x04_root.seed_paid_L 19 k y e ltac:(lia) K NF Fu ltac:(unfold Pnx in Y;lia) ltac:(fold P;lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
 fold C d r j P in M1,D1.
 pose proof (lin3i08_join.bottom_slots k U) as Bs. fold C in Bs.
 rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 M) in Bs. fold P in Bs.
 destruct (bottom_pairV0 19 P _ _ (y+P+4) e1 ltac:(unfold lin3f10_guard.rOK;(clear;lia)) L Pair ltac:(clear - L P Y;lia) ltac:(clear - Lim P;lia) M1) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 2 eexists. exists e2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (y+4*P+10) with (y+P+4+3*P+6) by lia;exact M2|].
 rewrite D1,Bs. cbn [lin3e729_slots.slotRuns]. rewrite <-D2. reflexivity.
Qed.
End lin3w41_root.

Module lin3x04_heads.
Import lin3e720_land lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3f01_site lin3e714_reserve
 lin3e787_seed lin3e714_train lin3e696_law lin3e696_last lin3e38_lvl lin3e437_six lin3e554_source lin3e668_law lin3f16_older lin3e93_sweep
 lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end lin3f18_sweep
 lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start lin3f40_pay lin3f27_link lin3v19_hbot lin3x04_site.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma seed_date k U :
 let C:=lin3e671_law.rootDate k in ~rootFirst k C -> fst (fst (seedAt k U))=S C.
Proof.
 intros C NF. unfold seedAt. cbv zeta. fold C.
 destruct (first_dec k C) as [X|_];[contradiction|].
 destruct (full_dec k C) as [X|_];[reflexivity|].
 destruct (slots k C) as [[[? ?] ?] ?]. reflexivity.
Qed.
Definition childRootS n gr : Prop :=
 let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 ~rootFirst k C /\
 forall U y e,
  Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) KV 0 (y+gr) 3 e' /\
   den (snd (seedAt k U)) 0inf=obj (den (secondOut k C U) 0inf).
Theorem child_root_empty n :
 let k:=level n in let C:=lin3e671_law.rootDate k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=0 -> childRootS n (upperP k+4).
Proof.
 intros k C K E L12 M. destruct (lin3v15_empty.empty_not_first k C (PeanoNat.Nat.lt_le_incl _ _ K) E) as (NF & NU).
 split;[exact NF|]. fold k C. intros U y e Y Lim A.
 destruct (lin3x04_root.empty_bottom k y e K E L12 M Y Lim A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[replace (y+(upperP k+4)) with (y+upperP k+4) by lia;exact Mg|].
 refine (eq_trans _ (D (secondOut k C U))). unfold seedAt. cbv zeta. fold C.
 destruct (first_dec k C) as [X|_];[contradiction|].
 destruct (full_dec k C) as [X|_];[contradiction|].
 unfold lin3v15_empty.emptySlot. cbv zeta. fold C.
 destruct (slots k C) as [[[? ?] ?] ?]. reflexivity.
Qed.
Theorem child_root_extra n :
 let k:=level n in let C:=lin3e671_law.rootDate k in
 7<=k -> ~rootFirst k C -> rootFull k C -> 12<=C -> C mod 4=1 -> childRootS n (2*upperP k+7).
Proof.
 intros k C K NF Fu L12 M.
 split;[exact NF|]. fold k C. intros U y e Y Lim A.
 destruct (lin3x04_root.extra_bottom k U y e K NF Fu L12 M Y Lim A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[replace (y+(2*upperP k+7)) with (y+2*upperP k+7) by lia;exact Mg|].
 refine (eq_trans _ D). unfold seedAt. cbv zeta. fold C.
 destruct (first_dec k C) as [X|_];[contradiction|].
 destruct (full_dec k C) as [X|X];[reflexivity|contradiction].
Qed.
Local Transparent secondOut lin3e668_law.finalCall lin3e223_place.upperP.
End lin3x04_heads.

Module lin3w41_head.
Import lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e699_guard
 lin3e706_single lin3e706_join lin3e112_join lin3e714_reserve lin3e787_seed lin3e504_hist lin3e714_train lin3e696_law lin3e696_last lin3e38_lvl
 lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3e93_sweep lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test
 lin3e695_law lin3e137_cnt lin3e705_end lin3f18_sweep lin3e659_bound lin3e729_caller lin3e716_iter lin3e653_start lin3f40_pay lin3f27_link
 lin3v19_hbot.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Definition childRootF n rc : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 ~rootFirst k C /\ 2*P+6<=rc<=3*P+7 /\ C+4<=q /\
 forall U y e,
  Pnx P+36<=y -> y+4*P+16<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 21 (p4 (Pnx P)) K1 1 (y+rc+(P+3)) 3 e' /\
   den (snd (seedAt k U)) 0inf=obj (den (secondOut k C U) 0inf).
Theorem child_root_full3 n :
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> ~rootFirst k C -> rootFull k C -> 12<=C -> C mod 4=3 -> C+4<=q -> childRootF n (3*P+7).
Proof.
 intros k q C P K NF Fu L12 M Cq. unfold childRootF. cbv zeta. fold k q C P.
 split;[exact NF|]. split;[clear;lia|]. split;[exact Cq|]. intros U y e Y Lim A.
 destruct (lin3w41_root.extra_bottom3 k U y e K NF Fu L12 M Y Lim A) as (o & l & e' & Run & Mg & D). fold C P in Mg,D.
 exists o,l,e'. split;[exact Run|]. split.
 - replace (y+(3*P+7)+(P+3)) with (y+4*P+10) by (clear;lia).
   exact (lin3i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg).
 - refine (eq_trans _ D). unfold seedAt. cbv zeta. fold C.
   destruct (first_dec k C) as [X|_];[contradiction|].
   destruct (full_dec k C) as [X|X];[reflexivity|contradiction].
Qed.
Local Opaque secondOut.
End lin3w41_head.

Module lin3x52_root.
Import lin3e720_land lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3f01_site lin3f10_guard
 lin3e714_reserve lin3e787_seed lin3e714_train lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source lin3e668_law lin3f16_older lin3e729_slots
 lin3e93_sweep lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end
 lin3f18_sweep lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start lin3f40_pay lin3f27_link lin3v19_hbot lin3x04_site.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma empty_some k : exists n G f b,lin3v15_empty.emptySlot k=(n,G,Some f,b).
Proof.
 unfold lin3v15_empty.emptySlot. cbv zeta.
 destruct (lin3e720_land.slots k (lin3e671_law.rootDate k)) as [[[a b] c] d]. eauto.
Qed.
Theorem empty_bottom2 k y e :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=2 ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) K1 1 (y+3*P+7) 3 e' /\
  forall T,den (lin3e729_slots.slotRuns P (lin3v15_empty.emptySlot k) T) 0inf=obj (den T 0inf).
Proof.
 intros C P K E L12 M Y Lim A.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (L:128<=P) by lia.
 destruct (lin3v15_empty.empty_slots_two k (PeanoNat.Nat.lt_le_incl _ _ K) E L12 M) as (Bo & Bf). fold P in Bo.
 destruct (empty_some k) as (n & G & f & b & Es).
 rewrite Es in Bo,Bf |- *. destruct b as [g|];cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bo,Bf;[|discriminate].
 destruct Bo as (_ & -> & W).
 destruct (lin3i24_link.pair_plain 19 P f g y e ltac:(unfold lin3f10_guard.rOK;lia) L W Y Lim A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[exact Mg|]. intro T. exact (D T).
Qed.
Definition childRootS2 n gr : Prop :=
 let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 ~rootFirst k C /\
 forall U y e,
  Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) K1 1 (y+gr) 3 e' /\
   den (snd (seedAt k U)) 0inf=obj (den (secondOut k C U) 0inf).
Theorem child_root_empty2 n :
 let k:=level n in let C:=lin3e671_law.rootDate k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=2 -> childRootS2 n (3*upperP k+7).
Proof.
 intros k C K E L12 M. destruct (lin3v15_empty.empty_not_first k C (PeanoNat.Nat.lt_le_incl _ _ K) E) as (NF & NU).
 split;[exact NF|]. fold k C. intros U y e Y Lim A.
 destruct (empty_bottom2 k y e K E L12 M Y Lim A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[replace (y+(3*upperP k+7)) with (y+3*upperP k+7) by lia;exact Mg|].
 refine (eq_trans _ (D (secondOut k C U))). unfold seedAt. cbv zeta. fold C.
 destruct (first_dec k C) as [X|_];[contradiction|].
 destruct (full_dec k C) as [X|_];[contradiction|].
 unfold lin3v15_empty.emptySlot. cbv zeta. fold C.
 destruct (slots k C) as [[[? ?] ?] ?]. reflexivity.
Qed.
Local Transparent secondOut lin3e668_law.finalCall lin3e223_place.upperP.
End lin3x52_root.

Module lin3xt3_two.
(* Row two unpaid, read by the child's register behind any root, for every level.
   TwoRead n fr mg3 fr3 : whatever front fr in {F1,FE,FV} the root leaves, the register reads what secondOut leaves of row two, ends in front fr3 with margin mg3 and grows by at most the bound of the ordinary child step. two_odd : date 1 or 3 mod 4; two_low : date 2 mod 4. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e699_guard lin3e706_single
 lin3e706_join lin3e112_join lin3f10_guard lin3e714_reserve lin3e787_seed lin3e714_train lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source
 lin3e668_law lin3f16_older lin3e93_sweep lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test lin3e695_law lin3e705_end lin3f55_rows
 lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start lin3f40_pay lin3f27_link lin3v19_hbot.
Local Notation dP := lin3e41_tow.dP.
Local Notation dlam := lin3e41_tow.dlam.
Local Notation dkap := lin3e41_tow.dkap.
Local Notation dc := lin3e41_tow.dc.
Local Notation dh := lin3e41_tow.dh.
Local Notation RegA := lin3e42_fast.RegA.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation mZ := lin3e9_inv.mZ.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Notation finalK k := (finalCall (lin3e671_law.rootDate k)).
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation savedCount := lin3e716_iter.savedCount.
Definition twoGrow k : nat := let m:=finalK k in let x:=horizonX k in m/2+S (m-x)*(Pnx (upperP k)+3)+x/2+3*Pnx (upperP k)+10.
Definition TwoRead n fr (mg3:Z) fr3 : Prop :=
 let k:=level n in let P:=upperP k in rOK mg3 /\
 forall U y e,4*P+45<=y<=limit P+P+2 -> frontAt 21 (Pnx P) fr y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt mg3 (Pnx (Pnx P)) fr3 y' e' /\ y<=y'<=y+twoGrow k /\
  den (secondOut k (lin3e671_law.rootDate k) U) 0inf=obj (den U 0inf).
Definition oddTwo k : Prop :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalK k in
 secondToll k=false /\ x mod 2=1 /\ lin3v18_second.lowOK k /\ x+4<=m /\ 2*(8*k+64)<=x /\
 (lin3e227_upper.tollL (lin3e41_tow.dP d)<=rowPrice d r (S x))%Z /\ wideMarker d r (S x)+2<=S x/2 /\ 0<wideMarker d r m.
(* The sizes of row two, from the level alone. *)
Local Transparent finalCall upperP midLow.
Lemma two_rooms n z : let k:=level n in let P:=upperP k in let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalK k in
 k=z+7 -> x+4<=m -> 64<=4*P+45 /\ Pnx (Pnx P)+37<=4*P+45+midLow d r (S x) (S m) /\ limit P+P+2+rowGrow d r (S x) (S m)+3<=limit (Pnx P) /\
 rowGrow d r (S x) (S m)<=twoGrow k.
Proof.
 intros k P d r2 x m Kz T4. assert (K:7<=k) by lia.
 set (C:=lin3e671_law.rootDate k) in *.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv. fold C. revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. clear - C Dv k;lia. }
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m+4<=P) by (clear -C12 CH HF EP;lia).
 assert (Xm:x<m) by lia.
 pose proof (lin3v23_unpaid.low_grow k C K Xm) as LG. cbv zeta in LG. fold d r2 m x P in LG.
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
 destruct (lin3f71_body.body_rooms P (S (m-x)) (x/2) (m/2) ltac:(clear - T4 Xm m x;lia) ltac:(clear - C C12 CH EP HF P T4 Xm k m x;lia) ltac:(clear - C C12 CH EP HF P T4 X2' Xm k m x;lia) ltac:(clear - C C12 CH EP HF M2' P T4 Xm k m x;lia)) as (_ & _ & Hi).
 assert (ML:(m-x)*(Pnx P+3)<=midLow d r2 (S x) (S m)).
 { unfold midLow. change (dP d) with (Pnx P). replace (S m-S x) with (S (m-x-1)) by lia. replace (S (m-x-1)) with (m-x) by lia. lia. }
 pose proof (Nat.mul_le_mono_r 4 (m-x) (Pnx P+3) ltac:(lia)) as M4.
 split;[clear -EP;lia|]. split.
 { revert ML M4. generalize (midLow d r2 (S x) (S m)),((m-x)*(Pnx P+3)). clearbody P. clear. unfold Pnx. intros. lia. }
 split;[|exact LG].
 revert Hi LG. generalize (rowGrow d r2 (S x) (S m)),(limit (Pnx P)),(limit P). clearbody P. clear. intros. lia.
Qed.
(* a guard gives the reading *)
Local Opaque finalCall upperP midLow.
Theorem read_of_guard n z v fr fr3 : let k:=level n in let P:=upperP k in let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalK k in
 k=z+7 -> x+4<=m -> (forall U,secondOut k (lin3e671_law.rootDate k) U=rowRuns d r (S x) (S m) v U) ->
 lin3w07_rowp.rowGuard3 21 d r (S x) (S m) v fr (4*P+45) (limit P+P+2) -> rowFront d r (S x) (S m) v fr=fr3 -> TwoRead n fr (21+botMg v)%Z fr3.
Proof.
 intros k P d r x m Kz T4 Out G Fr. destruct (two_rooms n z Kz T4) as (_ & _ & _ & Gr). fold k P d r x m in Gr.
 unfold TwoRead. cbv zeta. fold k P. split;[pose proof (botMg_bound v);unfold rOK;lia|].
 intros U y e Y H.
 destruct (lin3w07_rowp.row_link3 21 d r (S x) (S m) v fr _ _ y e G Y H) as (o & l & e' & y' & Run & M & W & D).
 exists o,l,e',y'. split;[exact Run|]. split;[rewrite <-Fr;exact M|]. split;[clear -W Gr;lia|]. rewrite Out. exact (D U).
Qed.
Section Odd.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation d := (secondD k).
Local Notation r := (initialUpper k).
Local Notation x := (horizonX k).
Local Notation m := (finalK k).
Hypothesis Kz : k=z+7.
Hypothesis O : oddTwo k.
Lemma K7 : 7<=k. Proof. clear -Kz. lia. Qed.
Theorem odd_out U : secondOut k (lin3e671_law.rootDate k) U=rowRuns d r (S x) (S m) (crossOf d r x) U.
Proof.
 destruct O as (Tl & Od & Ok & T4 & _). destruct (Ok Od) as (Cap & Lay).
 rewrite (lin3v18_second.second_low_odd k (lin3e671_law.rootDate k) U Tl Od ltac:(lia) Cap Lay). reflexivity.
Qed.
Lemma odd_money : (4*lin3e41_tow.dM d<=4^Z.of_nat (dP d))%Z.
Proof.
 change (4*lin3e40_l3.M3K k<=4^Z.of_nat (PL k 2))%Z. unfold lin3e40_l3.M3K. pose proof (Nat2Z.is_nonneg (PL k 2)). lia.
Qed.
Lemma odd_row : exists i,dlam d=lamT i /\ RegA (dP d) /\ lin3e725_tag.plainRow d r /\ lin3e318_three.rapid d /\ linedUp d /\ lin3e695_turn.markedFrom d r x /\
 ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z /\ lin3e665_align.durable d r (S x) /\ lin3f56_lean.clearOK d r (S x) /\ (forall a,a<x -> lin3e570_row.rowFund d r a).
Proof.
 pose proof K7 as K. destruct O as (Tl & Od & Ok & T4 & Big & _).
 pose proof (lin3e725_tag.plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl.
 destruct (proj2 (lin3e786_ready.second_ready k x m (PeanoNat.Nat.lt_le_incl _ _ K) (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) ltac:(lia)) ltac:(lia)) as (V & Li & Rp & Du & Line & Mk).
 pose proof (lin3w18_low.aligned_next d r x (proj1 V) ltac:(lia) Od Mk) as Al.
 exists 1. split;[exact Li|]. split;[exact (lin3e42_fast.regA_PL k 2 ltac:(lia))|]. split;[exact Pl|]. split;[exact Rp|]. split;[exact Line|]. split;[exact Mk|].
 split;[exact (lin3e41_fin.hres3_T k ltac:(lia))|].
 split;[exact (lin3e665_align.later_aligned d r (S x) (proj1 V) (lin3e316_wide.wide_middle k _ _ _ ltac:(lia)) (lin3e41_fin.hres3_T k ltac:(lia)) Al)|].
 split;[exact (proj1 (lin3h95_scale.second_lean d r k (S x) (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl eq_refl eq_refl Pl Rp ltac:(lia)))|].
 intros a A. exact (lin3e596_link.regular_paid3 k _ a ltac:(lia) (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) A).
Qed.
Theorem odd_guard fr : lin3w07_rowp.rowGuard3 21 d r (S x) (S m) (crossOf d r x) fr (4*upperP k+45) (limit (upperP k)+upperP k+2) /\
 rowFront d r (S x) (S m) (crossOf d r x) fr=(if x mod 4 =? 1 then FV else F1).
Proof.
 pose proof K7 as K. destruct odd_row as (i & Li & R & A & Rp & Ln & Mk & Hr & Du & Cl & Fund).
 pose proof odd_money as M. destruct O as (Tl & Od & Ok & T4 & Big & Pd & Ma & Mb). destruct (Ok Od) as (Cap & _).
 destruct (two_rooms n z Kz T4) as (L64 & Mid & Hi & _).
 assert (X9:9<=x) by lia. assert (J:S x<S m) by (clear - T4;lia). assert (Last:0<wideMarker d r (S m-1)) by (replace (S m-1) with m by lia;exact Mb).
 assert (R0:rOK 21) by (unfold rOK;lia). assert (R2:rOK (21+2)) by (unfold rOK;lia).
 split;[|eapply lin3w36_row.cross_front;eassumption].
 assert (Keep:lin3f26_generic.row_guards d r (S x) (S x/2) (S m-S x) /\ savedCount d r (S x) (S x/2) (S m-S x)=wideMarker d r (S m-1)).
 { refine (proj2 _). eapply lin3w36_row.low_keep;eassumption. }
 destruct Keep as (Gd & Sv).
 destruct (lin3f56_lean.lean_triple d r (S x) A Rp ltac:(clear - X9;lia) Cl) as (Hp & Hm & He).
 pose proof (lin3e725_tag.emitted_tags d r (S m-1) A) as Tg. replace (S (S m-1)) with (S m) in Tg by (clear - Big Hr Kz T4;lia).
 pose proof (proj1 (proj1 R)) as Sz.
 assert (Nv:afterGaps fr (wideMarker d r (S m-1))<>FV) by (destruct (wideMarker d r (S m-1));[inversion Last|destruct fr;discriminate]).
 destruct (lin3v18_slot.odd_phase x X9 Od) as (j & [E|E]).
 - left. unfold lin3f55_rows.rowGuard2. cbv zeta. rewrite Sv.
   split;[exact R0|]. split;[exact R2|]. split;[lia|]. split;[exact Ln|]. split;[intros _;exact (conj Hp (conj Hm He))|].
   split;[exact Gd|]. split;[exact Tg|]. split;[intros _;exact Nv|]. split;[|exact (conj L64 (conj Mid Hi))].
   assert (F:exists nn G,returnFields d r x=(nn,G,None,None) /\ crossOf d r x=(S nn,sixGap (dP d),Some (lin3e288_reserve.hold (dP d) G (lin3e570_row.rowPrice d r x)),None) /\
     lin3f54_fee.feeOK2 (dP d) (lin3e288_reserve.hold (dP d) G (lin3e570_row.rowPrice d r x))) by (eapply lin3w36_row.cross_fee;eassumption).
   destruct F as (nn & G & _ & Ec & Fo). rewrite Ec.
   destruct (S m-S x) as [|t] eqn:Et;[(clear - Et J T4;lia)|]. cbn [midFront]. split;[discriminate|]. split;[reflexivity|exact Fo].
 - right. unfold lin3w07_rowp.rowGuardP. cbv zeta. rewrite Sv.
   split;[exact R0|]. split;[exact R2|]. split;[lia|]. split;[exact Ln|]. split;[(clear - J T4;lia)|].
   split;[exact Hp|]. split;[exact Hm|]. split;[exact He|]. split;[exact Gd|]. split;[exact Tg|]. split;[exact Nv|].
   split;[eapply lin3w36_row.cross_pair;eassumption|exact (conj L64 (conj Mid Hi))].
Qed.
Theorem two_odd fr : TwoRead n fr (21+botMg (crossOf d r x))%Z (if x mod 4 =? 1 then FV else F1).
Proof.
 destruct (odd_guard fr) as (G & F). exact (read_of_guard n z _ fr _ Kz (proj1 (proj2 (proj2 (proj2 O)))) odd_out G F).
Qed.
End Odd.
(* date 2 mod 4, at any front *)
Local Transparent rowFront.
Theorem two_low n z fr : let k:=level n in k=z+7 -> lin3x04_dec.lowDec k -> TwoRead n fr (21+botMg (lin3v18_second.spentFields k))%Z F1.
Proof.
 intros k Kz Ld. destruct (lin3x04_dec.low_guard_dec n z Kz Ld) as (G & Fr). fold k in G,Fr.
 pose proof Ld as (X4 & Tl & T4 & Wx & Cl & Kp). assert (T4':horizonX k+4<=finalK k) by (clear -T4;lia).
 assert (Ev:horizonX k mod 2=0).
 { clear G Fr Kp Cl. pose proof (Nat.div_mod (horizonX k) 4 ltac:(lia)). pose proof (Nat.div_mod (horizonX k) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (horizonX k) 2 ltac:(lia)). lia. }
 refine (read_of_guard n z _ fr F1 Kz T4'  (fun U=>lin3v18_second.second_low_even k _ U Tl Ev) _ _).
 - left. unfold lin3f55_rows.rowGuard2 in G|-*. cbv zeta in G|-*. fold k in G|-*.
   destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & _ & G9 & G10).
   split;[exact G1|]. split;[exact G2|]. split;[exact G3|]. split;[exact G4|]. split;[exact G5|]. split;[exact G6|]. split;[exact G7|].
   destruct (proj2 (proj2 (proj2 (proj2 (proj2 Kp)))) (finalK k-horizonX k-1) ltac:(clear -T4;lia)) as (Wp & _).
   replace (S (horizonX k)+(finalK k-horizonX k-1)) with (finalK k) in Wp by (clear -T4;lia).
   assert (Ea:exists a,S (finalK k)-S (horizonX k)=S a /\ S (horizonX k)+a=finalK k) by (exists (finalK k-horizonX k-1);clear -T4;lia). destruct Ea as (a & Ea & Eb).
   rewrite Ea in G9|-*. cbn [midFront savedCount] in G9|-*. rewrite Eb.
   split;[intros _;destruct (wideMarker (secondD k) (initialUpper k) (finalK k));[inversion Wp|destruct fr;discriminate]|]. split;[exact G9|exact G10].
 - unfold rowFront. destruct (S (finalK k)-S (horizonX k)) as [|a] eqn:Ea;[clear -Ea T4;lia|]. unfold rowFront in Fr. rewrite Ea in Fr. exact Fr.
Qed.
End lin3xt3_two.
