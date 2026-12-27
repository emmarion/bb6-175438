(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e224_to_e483_uniform e232_to_e493_land e234_to_h08_back e239_to_e506_start
 e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e30_to_e40_chk e343_to_e695_law e409_to_h50_bridge e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e51_to_e93_frz e601_to_zh2_arm e648_to_x93_return
 e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e734_to_x03_tape
 e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold e84_to_e714_step ex1_to_ya1_cond f02_to_zq_fold
 f14_to_v07_marg f14_to_v16_word f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop f78_to_f81_top i04_to_v06_grow i12_to_w12_guards i47_to_v14_pinchs
 v04_band_to_bsite v14_to_v15_turn v15_to_x01_empty v19_to_w37_seed w14_to_xf5_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x04_root.
Import lin3e51_sweepv lin3e111_int lin3e257_measured lin3e259_index lin3e35_hcr lin3e718_object lin3f17_item lin3f23_read lin3e41_tow lin3b2_rle
 lin3e17_val lin3e20_zone lin3e525_tick lin3e671_law lin3e0_fastphi lin3e223_place lin3e707_train lin3f10_guard lin3e714_reserve lin3e504_hist
 lin3e714_train lin3e695_law lin3e696_last lin3e716_rear lin3e786_fields lin3f20_seed lin3e38_lvl lin3e786_switch lin3e105_skel lin3e729_slots
 lin3e93_sweep lin3f27_link lin3e714_step lin3e707_cost lin3f54_fee.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits
 lin3e699_pin.measured lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom
 lin3e716_iter.rearAfter lin3e653_start.horizonX p4 lin3e111_marg.BQ.
Lemma bottom_feeV0 mg P y q s :
 lin3f10_guard.rOK mg -> 128<=P -> lin3f54_fee.feeOK2 P y -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+P+4<=limit P ->
 margin mg (p4 P) KV 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ margin (mg+1) (p4 (Pnx P)) KV 0 (q+P+3) 3 e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (Fl & Fu & Fr) Q Lim H.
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
 pose proof (lin3e707_cost.small_cost (Pnx P) (q+P) ltac:(unfold Pnx;lia)
   ltac:(pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia));change ((4*Pnx P+16)^2) with (limit (Pnx P));lia)) as S0.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;(clear - L;lia))) as Bp.
 pose proof (Fl (q+P) ltac:(lia)) as A.
 destruct (lin3e714_step.bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P) a y KV 0 (3+(q+P)) ltac:(lia)
   S0 Bp ltac:(unfold Pnx in Q;lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
 rewrite Fr in V.
 assert (O:vobj s (OA (sixGap P::dtsN P) y)=Some u) by (cbn [vobj];rewrite Tr;exact F).
 do 2 eexists. exists u. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
 split;[replace (q+P+3) with (3+(q+P)) by lia;exact V|].
 intro T. rewrite (view_unit [sixGap P] P y T ltac:(lia)). reflexivity.
Qed.
Theorem seed_paid_L mg k q s :
 let C:=lin3e671_law.rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=lin3e259_index.markerAt 2 C in
 let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C ->
 64<=q -> q+P+4<=limit P ->
 margin mg (p4 P) KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ margin mg (p4 P) KV 0 (q+P+4) 3 e /\
  forall B,den (lin3e716_rear.paidRear d r C j B) 0inf=obj (den B 0inf).
Proof.
 intros C d r j P R K NF Y Q V A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 pose proof (lin3f20_seed.full_end k (q+P+1) (PeanoNat.Nat.lt_le_incl _ _ K) NF Y ltac:(fold P;lia)) as E. fold C d r j P in E.
 destruct (lin3f17_item.paid_train mg KE 0 R ltac:(discriminate) P q s L Q ltac:(lia) A) as (a & Tr & Va).
 destruct (lin3f20_seed.unit_alone mg P false s a _ _ (q+P+1) R L ltac:(lia) ltac:(lia) E Tr Va) as (u & O & M).
 do 2 eexists. exists u. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split.
 - replace (q+P+4) with (3+(q+P+1)) by lia. exact M.
 - intro B. unfold lin3e716_rear.paidRear. fold P. change (dP d) with P.
   rewrite (view_unit [sixGap P] P _ B ltac:(lia)). reflexivity.
Qed.
Theorem empty_bottom k y e :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=0 ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) KV 0 (y+P+4) 3 e' /\
  forall T,den (lin3e729_slots.slotRuns P (lin3v15_empty.emptySlot k) T) 0inf=obj (den T 0inf).
Proof.
 intros C P K E L12 M Y Lim A.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (L:128<=P) by lia.
 destruct (lin3v15_empty.empty_slots_zero k (PeanoNat.Nat.lt_le_incl _ _ K) E L12 M) as (Bo & Bf). fold P in Bo.
 destruct (lin3v15_empty.emptySlot k) as [[[n G] [f|]] [g|]] eqn:Es;cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bo,Bf;
  try discriminate.
 destruct Bo as (_ & _ & -> & (Fa & Fb)).
 assert (Fr:rN f=3) by (injection Bf as X;exact X).
 assert (Fee:lin3f54_fee.feeOK2 P f).
 { split;[|exact (conj Fb Fr)]. intros q Q.
   pose proof (lin3e707_cost.small_cost P q L ltac:(unfold limit in Q;lia)). lia. }
 destruct (lin3f80_f54_fee.bottom_fee2 19 P lin3f27_link.FE f y e ltac:(unfold lin3f10_guard.rOK;(clear;lia)) L ltac:(discriminate) Fee ltac:(clear - L976 P Y;lia) ltac:(clear - L976 Lim P;lia) A)
  as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[exact Mg|]. intro T. exact (D T).
Qed.
Theorem extra_bottom k U y e :
 let C:=lin3e671_law.rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=lin3e259_index.markerAt 2 C in
 let P:=upperP k in
 7<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 12<=C -> C mod 4=1 ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) KV 0 (y+2*P+7) 3 e' /\
  den (lin3e716_rear.paidRear d r C j (lin3e786_fields.rootBottom k U)) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C d r j P K NF Fu L12 M Y Lim A.
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (L:128<=P) by lia.
 destruct (seed_paid_L 19 k y e ltac:(clear;lia) K NF Fu ltac:(unfold Pnx in Y;(clear - L976 P Y;lia)) ltac:(fold P;(clear - L976 Lim P;lia)) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
 fold C d r j P in M1,D1.
 destruct (lin3v22_root.root_guard_one2 k C K F L12 M) as (Bg & _). fold P in Bg.
 pose proof (lin3i08_join.bottom_slots k U) as Bs. fold C in Bs.
 rewrite (lin3v10_slot.slots_one k C L12 M) in Bg,Bs. cbv zeta in Bg,Bs. cbn [lin3f54_fee.botGuard2] in Bg.
 destruct Bg as (_ & G6 & Fee).
 destruct (bottom_feeV0 19 P _ (y+P+4) e1 ltac:(unfold lin3f10_guard.rOK;(clear;lia)) L Fee ltac:(clear - L976 P Y;lia) ltac:(clear - L976 Lim P;lia) M1) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 2 eexists. exists e2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (y+2*P+7) with (y+P+4+P+3) by lia;exact M2|].
 rewrite D1,Bs. rewrite <-D2. reflexivity.
Qed.
End lin3x04_root.

Module lin3x04_site.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e787_visit lin3e368_origin lin3e36_res lin3e700_space lin3e787_site lin3e91_chain lin3e787_stop
 lin3f01_enter lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site.
Local Opaque lin3e223_place.upperP lastTurn lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3e787_pair.pairSite
 lin3e787_shift.beforeShift lin3f01_trail.headFits lin3f01_trail.tailAt lin3f02_child.atChild lin3e706_single.rearRuns lin3e706_single.finalPlan.
Definition siteLaw n mode : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall U c,lin3e787_site.siteAt n U c -> exists dst,c -[tm]->+ dst /\ childSite n q (lastRear k U) mode dst.
Theorem site_law_guard n mode :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=mode -> tailGuard n q mode -> siteLaw n mode.
Proof.
 intros k q K Four Cs Guard U c Site. rewrite <-Cs in *.
 exact (lin3f02_site.site_child n U c K Four Guard Site).
Qed.
Theorem site_law_merge n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3v04_band.fullBand k q -> siteLaw n lin3e787_stop.MergeTwo.
Proof.
 intros k q K Four B U c Site. fold k q.
 destruct (four_single n Four) as (E & One).
 destruct (lin3v04_bsite.site_merge_band n U c K B Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (turn_facts n q (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:firstIndex false h=i0K k+a).
 { rewrite Ea. unfold trailIndex,pairBase,firstIndex,origin in *. lia. }
 destruct (tail_child n (Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
End lin3x04_site.

Module lin3x04_size.
Import lin3e668_law lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end lin3e137_cnt
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation baseH := lin3v19_hbot.baseH.
Local Notation upperP := lin3e223_place.upperP.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Local Transparent lin3f27_link.rowGrow lin3e668_law.finalCall.
Lemma cap_arith36 (p F C q c zz ut:Z) :
 (0<=zz -> 0<=ut -> 0<=q -> 0<=C -> 0<=p -> C<=q ->
 3*p+11=368*F -> 1024*(zz+1)<=F ->
 2000*p<=73984*(C+1)+2000*(2*(zz+7)+171) ->
 35991*(q+1)+1000*(2*(zz+7)+129)<1000*p -> 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) ->
 6*c+3*(zz+4)+19<=184*F -> 2*ut+8*q+36<=c ->
 ut*(2*p+5)+(3*(q-C)+5)*(8*p+19)<=6*(F*p)+6*F)%Z.
Proof.
 intros Z0 U0 Q0 C0 P0 CQ HF FL RL TH TL CN CU.
 assert (H1:(863808*ut<=11976*p-23952*zz+3542328)%Z) by lia.
 assert (H2:(2662758144*(q-C)<=2002000*p-4004000*zz+2736958000)%Z) by lia.
 assert (QC:(0<=q-C)%Z) by lia.
 assert (PB:(125000<=p)%Z) by lia.
 clear RL TH TL CN CU.
 set (d:=q-C) in *.
 assert (M1:(863808*(ut*p)<=11976*(p*p)-23952*(zz*p)+3542328*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H1). lia. }
 assert (M2:(2662758144*(d*p)<=2002000*(p*p)-4004000*(zz*p)+2736958000*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H2). lia. }
 assert (M3:(0<=zz*p)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (M4:(368*(F*p)=3*(p*p)+11*p)%Z).
 { assert (X:((3*p+11)*p=368*F*p)%Z) by (rewrite HF;reflexivity). lia. }
 assert (M5:(125000*p<=p*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PB). lia. }
 replace (ut*(2*p+5))%Z with (2*(ut*p)+5*ut)%Z by ring.
 replace ((3*d+5)*(8*p+19))%Z with (24*(d*p)+57*d+40*p+95)%Z by ring.
 revert M1 M2 M3 M4 M5 H1 H2 HF QC U0 P0 Z0. generalize (p*p)%Z,(zz*p)%Z,(ut*p)%Z,(d*p)%Z,(F*p)%Z. clear. intros. lia.
Qed.
Local Open Scope nat_scope.
Lemma base_cap36 n z hh :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let P:=upperP k in
 let T:=dP (profile k (S z)) in
 k=z+7 -> 8*q+36<=2*hh ->
 baseH n hh+2*((S (S q)-C)*(P+3))<=3*T.
Proof.
 intros k q C P T K Hh.
 pose proof (lin3v06_coarse.level_system n z K) as LS. cbv zeta in LS. fold k q C in LS.
 destruct LS as (HF & FL & _ & RL & TH & TL & _ & CN).
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & HT2 & _). cbv zeta in HT2. fold T in HT2.
 destruct (lin3v06_coarse.coarse_turn n z K) as (_ & Cq & Cnt). fold k q C in Cq,Cnt.
 unfold lin3v19_hbot.baseH. cbv zeta. fold k q C P.
 set (ut:=lin3e705_end.turnsLeft (S n) hh).
 assert (CU:2*ut+8*q+36<=cntA (S n) false).
 { unfold ut,lin3e705_end.turnsLeft.
   pose proof (Nat.div_mod_eq (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2) as DM.
   revert DM. generalize ((cntA (S n) false-2*hh-lin3e705_end.leftCount (S n))/2),
     ((cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) mod 2). intros a b DM. lia. }
 pose proof (cap_arith36 (Z.of_nat (P0K k)) (Z.of_nat (4^(5+z))) (Z.of_nat C) (Z.of_nat q)
   (Z.of_nat (cntA (S n) false)) (Z.of_nat z) (Z.of_nat ut) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) HF FL RL TH TL CN ltac:(lia)) as FA.
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 rewrite EK,EP.
 revert FA HT2 Cq. generalize (4^(5+z)),(P0K k). clearbody ut q T C. clear.
 intros F p FA HT2 Cq.
 assert (exists d,q=C+d) as (d & ->) by (exists (q-C);lia).
 replace (S (C+d-C)) with (d+1) by lia. replace (S (S (C+d))-C) with (d+2) by lia.
 replace (Z.of_nat (C+d)-Z.of_nat C)%Z with (Z.of_nat d) in FA by lia.
 assert (E:ut*(2*p+2+3)+(d+1)*(8*p+16+3)+2*((d+2)*(8*p+16+3))=ut*(2*p+5)+(3*d+5)*(8*p+19)) by ring.
 rewrite E. clear E.
 assert (G:ut*(2*p+5)+(3*d+5)*(8*p+19)<=6*(F*p)+6*F).
 { apply Nat2Z.inj_le. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_add,!Nat2Z.inj_mul. exact FA. }
 replace (F*(2*p+2)) with (2*(F*p)+2*F) in HT2 by ring. lia.
Qed.
End lin3x04_size.

Module lin3x04_step.
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3f01_site lin3e504_hist
 lin3e714_train lin3e707_token lin3e696_law lin3e437_six lin3e554_source lin3e668_law lin3e20_zone lin3e756_wide lin3e584_row lin3e786_switch
 lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3f18_sweep lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start
 lin3e112_cls lin3f02_site lin3f27_link lin3f49_tail lin3i30_top lin3v17_cstep lin3v19_hbot lin3x04_site.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma pk_big k : 7<=k -> 422<=PK k.
Proof. intro K. destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). unfold PK. lia. Qed.
End lin3x04_step.

Module lin3w14_head.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3f01_site lin3f10_guard lin3e714_reserve
 lin3e714_train lin3e707_token lin3e696_law lin3e786_fields lin3e38_lvl lin3e437_six lin3e554_source lin3e668_law lin3f16_older lin3e93_sweep
 lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end lin3e659_bound
 lin3e729_caller lin3f27_fold lin3e653_start lin3f40_pay lin3f27_link lin3f54_fee lin3v19_hbot lin3x04_site lin3w14_stop.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps rootBottom
 lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma root_bottom_T k U y e :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> C mod 4=1 ->
 Pnx P+36<=y -> y+3*P+12<=limit P ->
 (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\
  frontAt (19+1) (Pnx P) FV y' e' /\ y<=y'<=y+3*P+9 /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P K L12 M Y Lim [A|[_ A]].
 - exact (lin3v22_root.root_bottom_front k U 19 FV y e K L12 (or_intror (conj M eq_refl))
     ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Y Lim A).
 - pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
   pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
   destruct (lin3v22_root.root_guard_one2 k C K F L12 M) as (Bg & _). fold P in Bg.
   pose proof (lin3i08_join.bottom_slots k U) as Bs. fold C in Bs.
   rewrite (lin3v10_slot.slots_one k C L12 M) in Bg,Bs. cbv zeta in Bg,Bs. cbn [lin3f54_fee.botGuard2] in Bg.
   destruct Bg as (_ & _ & Fee).
   destruct (lin3x04_root.bottom_feeV0 19 P _ (S y) e ltac:(unfold lin3f10_guard.rOK;lia) ltac:(lia) Fee ltac:(lia) ltac:(lia) A)
     as (o2 & l2 & e2 & Run2 & M2 & D2).
   exists o2,l2,e2,(S y+P+3). split;[exact Run2|]. split;[exact M2|]. split;[lia|].
   rewrite Bs. rewrite <-D2. reflexivity.
Qed.
Local Transparent secondOut lin3e668_law.finalCall lin3e223_place.upperP.
End lin3w14_head.
