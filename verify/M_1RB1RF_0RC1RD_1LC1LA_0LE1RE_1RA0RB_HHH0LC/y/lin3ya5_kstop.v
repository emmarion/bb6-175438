From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_marg lin3e137_cnt lin3e227_upper lin3e27_geo lin3e570_row lin3e573_order lin3e653_find lin3e653_site lin3e699_pin lin3e712_rest lin3e786_fields lin3f01_enter lin3f01_trail.
From L3 Require lin3e257_measured lin3e504_hist lin3e671_law lin3e707_token lin3e715_saved lin3f27_link lin3f79_base lin3xs6_z_f80_f17_row lin3x05_guard lin3x05_site.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e91_chain lin3e107_cfold lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e663_drift lin3e669_origin lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e259_index lin3e663_rate lin3e93_sweep.
From L3 Require Import lin3e719_rewind lin3e107_cfold lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e715_saved lin3e671_law lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_switch lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e107_cfold lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e41_tow lin3e221_loop.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e91_chain lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e107_cfold lin3f01_site lin3f02_site lin3e112_join lin3e112_cls lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e715_saved lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e729_caller lin3e626_kind lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3f29_tail lin3f30_ten lin3f34_entry lin3f31_ten lin3xs6_z_f31_ten lin3f49_tail lin3f49_data lin3e584_row lin3f30_class lin3e786_switch lin3e786_test lin3e705_end lin3e112_cls.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e663_drift lin3e663_rate lin3f58_rear lin3f34_entry lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry lin3f40_pay lin3xs6_z_f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f49_data lin3f58_rear lin3f27_link lin3xs6_z_f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f31_ten lin3xs6_z_f31_ten lin3f85_top lin3xs6_z_f85_top lin3i30_top lin3xs6_z_i30_top lin3v17_cstep lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3x04_pass lin3xs6_z_x04_pass lin3x04_exits lin3xs6_z_x04_exits.
From L3 Require lin3xs6_z_ex4_ostop lin3x48_gstop lin3xs6_z_x48_gstop.
From L3 Require Import lin3xu4_kstopo.
From L3 Require lin3e137_cnt lin3e653_start lin3e712_rest lin3e786_fields lin3e786_switch lin3f01_enter lin3f01_trail.
From L3 Require lin3e257_measured lin3e504_hist lin3e671_law lin3e707_token lin3e715_saved lin3e787_visit lin3f79_base lin3xs6_z_f80_f17_row lin3x04_seed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From L3 Require Import lin3e20_zone.
From L3 Require Import lin3e696_law lin3e671_law lin3e787_visit lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3e699_pin lin3f01_guard.
From L3 Require Import lin3e705_end lin3f01_guard lin3e659_bound lin3e716_iter lin3e787_visit lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e715_saved lin3f18_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_pass lin3xs6_z_x04_pass lin3x04_exits lin3xs6_z_x04_exits.
From L3 Require lin3xs6_z_w37_stop lin3x48_gstop lin3xs6_z_x48_gstop.
From L3 Require Import lin3xu4_kstop.
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e37_lean lin3e38_lvl lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e730_pass lin3e786_fields lin3e786_switch lin3e787_seed lin3e787_visit lin3e93_sweep lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f79_base lin3f80_f24_pass lin3xs6_z_f80_f24_pass lin3v19_hbot lin3xs6_z_v19_hbot lin3w14_rewind lin3xs6_z_w14_rewind lin3w14_stop lin3xs6_z_w14_stop lin3x04_pass lin3xs6_z_x04_pass.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e93_sweep.
From L3 Require Import lin3e716_iter lin3e259_index lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e715_saved lin3e695_law lin3e671_law lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_fields lin3e786_switch lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e730_pass lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3b2_rle lin3e20_zone.
From L3 Require Import lin3e671_law lin3e712_rest lin3e786_fields lin3e787_visit lin3e730_pass lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e112_join lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e716_iter lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e695_law lin3e786_fields lin3e715_saved lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e730_pass lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e786_switch lin3e695_law lin3e705_end.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e716_iter lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3x04_pass lin3xs6_z_x04_pass lin3w14_stop lin3xs6_z_w14_stop.
From L3 Require Import lin3x48_gstop.
From L3 Require lin3ya8_z_xs9_part.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Opaque lin3e27_geo.lam2.
Local Opaque p4 lin3e111_marg.BQ.
Local Opaque horizonX initialUpper p4 lin3e111_marg.BQ.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation occRear := lin3x05_site.occRear.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter lin3e653_start.horizonX.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom rearAfter horizonX.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
(* lin3ya5_kstop: FROM AN EXIT BEHIND THE CHILD TO THE CHILD STOP, for the three roots, the size read at ANY head hh.  Over the base, no level cap.
   Written by work/lin3ya5/gen_kstop.py.  trailExitS is lin3x48_gstop.trailExitG without its clause h=hh, so a trail of 22+4q pairs (the fourth merge) may state its size at 21+4q, inside `sizes`.
   free_of_exit, occ_of_exit, first_of_exit contain lin3xu4_kstop.stop_of_exitX, lin3xu4_kstopo.stop_of_exitOX and lin3x48_gstop.stopT_of_exitG (exit_plain). *)
Definition trailExitS n (TD:lin3x48_gstop.tdT) (hh cb:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear h a t g R Fb,
  TD rear h a t g R -> (L6K k<=g)%N ->
  exists e w c x obj len,
   lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ exitAt x 18 (p4 (upperP k)) w c e /\ (c=3 \/ x=XK /\ c=5) /\
   turnsLeft (S n) hh*(PK k+3)+cb+1<=w<=turnsLeft (S n) hh*(PK k+3)+cb+2+P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
    =obj (den (trailRuns (previousGaps k q) rear) 0inf).
Lemma exit_plain n TD hh cb : lin3xs6_z_x48_gstop.trailExitG n TD hh cb -> trailExitS n TD hh cb.
Proof.
 intros H rear h a t g R Fb Td Pay. destruct (H rear h a t g R Fb Td Pay) as (E & X). subst h. exact X.
Qed.
Theorem free_of_exit n (TD:lin3x48_gstop.tdT) hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 trailExitS n TD hh cb -> 4<=turnsLeft (S n) hh ->
 lin3xs6_z_w37_stop.childStopX n (fun U=>TD (lin3e787_visit.lastRear (level n) U)) hh cb.
Proof.
 intros k q K7 C0 Lm Choice Gap Ex U4. unfold lin3xs6_z_w37_stop.childStopX. cbv zeta. fold k q.
 intros U h a t g R Fb u m base Seed Td Pay.
 destruct (Ex _ h a t g R Fb Td Pay) as (e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 fold k q in Run,Mg,Sz,I.
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K7 Lm Choice Gap Seed) as (Root & Lt & Mb & Sw).
 fold q in Lt,Sw.
 split;[exact Root|]. split;[exact Lt|].
 set (uu:=turnsLeft (S n) hh) in *. set (P:=upperP k) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 pose proof (last_small k) as Ls. fold q in Ls.
 pose proof (older_count k q K7) as Oc.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & _). cbv zeta in Len.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;ring).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=uu*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (older_front k q (lastRear k U) x w c e0 K7 ltac:(rewrite Len;exact Lm) ltac:(lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 Oc Q2 Ls EK C0;lia) Cc Mg) as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 fold P in Rw1. rewrite Len in Rw1.
 set (L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) in *.
 assert (Lq:L<=q) by lia.
 destruct (lin3xs6_z_f80_f17_row.rewind_c 19 k u m (S (q-u)) ltac:(lia) K7 Root Sw (exitF x) (w+L-(match x with XV=>1 | _=>0 end)) e1
   ltac:(clear -Sz Mu4 EK Big Lm;destruct x;lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 M2 Mb Lq Ls EK C0;destruct x;cbn [exitF];lia) Rw1)
   as (o3 & l3 & e & y & Path & Rw & Y & I3).
 fold P in Rw,Y,I3. cbn [savedCount] in Y.
 replace (u+(q-u)) with q in Y by lia. fold L in Y.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact Rw|].
 split;[clear -Y Sz Lm;destruct x;cbn [exitF] in Y;lia|].
 split;[clear -Y Sz Lm Mb;destruct x;cbn [exitF] in Y;lia|].
 rewrite I,I2. unfold lastRear. rewrite Seed. fold q. rewrite I3. reflexivity.
Qed.
Theorem occ_of_exit n (TD:lin3x48_gstop.tdT) hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP (lowD k 3)))%Z -> occGap k ->
 trailExitS n TD hh cb -> 4<=turnsLeft (S n) hh ->
 lin3xs6_z_ex4_ostop.childStopOX n (fun U=>TD (lin3x05_site.occRear (level n) U)) hh cb.
Proof.
 intros k q K7 C0 Lm Odd XA Gap Ex U4. unfold lin3xs6_z_ex4_ostop.childStopOX. cbv zeta. fold k q.
 set (u:=S (rootDate k)). intros U h a t g R Fb Td Pay.
 destruct (Ex _ h a t g R Fb Td Pay) as (e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 fold k q in Run,Mg,Sz,I.
 destruct (occ_sweep k K7 Lm Odd XA Gap) as (Lt & Mb & Sw). set (m:=markerAt 2 (S (rootDate k))) in *.
 fold u in Lt,Sw. fold q in Lt,Sw. assert (Root:rootDate k<=u) by (unfold u;lia).
 set (uu:=turnsLeft (S n) hh) in *. set (P:=upperP k) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 pose proof (last_small k) as Ls. fold q in Ls.
 pose proof (older_count k q K7) as Oc.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & _). cbv zeta in Len.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;ring).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=uu*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (older_front k q (occRear k U) x w c e0 K7 ltac:(rewrite Len;exact Lm) ltac:(lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 Oc Q2 Ls EK C0;lia) Cc Mg) as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 fold P in Rw1. rewrite Len in Rw1.
 set (L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) in *.
 assert (Lq:L<=q) by lia.
 destruct (lin3xs6_z_f80_f17_row.rewind_c 19 k u m (S (q-u)) ltac:(lia) K7 Root Sw (exitF x) (w+L-(match x with XV=>1 | _=>0 end)) e1
   ltac:(clear -Sz Mu4 EK Big Lm;destruct x;lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 M2 Mb Lq Ls EK C0;destruct x;cbn [exitF];lia) Rw1)
   as (o3 & l3 & e & y & Path & Rw & Y & I3).
 fold P in Rw,Y,I3. cbn [savedCount] in Y.
 replace (u+(q-u)) with q in Y by lia. fold L in Y.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact Rw|].
 split;[clear -Y Sz Lm;destruct x;cbn [exitF] in Y;lia|].
 split;[clear -Y Sz Lm Mb;destruct x;cbn [exitF] in Y;lia|].
 rewrite I,I2. unfold lin3x05_site.occRear. cbv zeta. fold u m q. rewrite I3. reflexivity.
Qed.
Theorem first_of_exit n (TD:tdT) hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k (lin3e671_law.rootDate k) ->
 trailExitS n TD hh cb -> 4<=turnsLeft (S n) hh ->
 lin3ya8_z_xs9_part.stopAny n (fun U=>TD (lin3e787_visit.lastRear (level n) U)) hh cb.
Proof.
 intros k q K7 C0 Lm First Ex U4. unfold lin3ya8_z_xs9_part.stopAny. cbv zeta. fold k q.
 intros U h a t g R Fb Tdh Pay.
 destruct (Ex _ h a t g R Fb Tdh Pay) as (e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 fold k q in Run,Mg,Sz,I.
 set (uu:=turnsLeft (S n) hh) in *. set (P:=upperP k) in *. set (C:=lin3e671_law.rootDate k) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 pose proof (last_small k) as Ls. fold q in Ls.
 pose proof (older_count k q K7) as Oc.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-C)<=P0K k+1) by lia.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & _). cbv zeta in Len.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;ring).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=uu*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (older_front k q (lastRear k U) x w c e0 K7 ltac:(rewrite Len;exact Lm) ltac:(lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 Oc Q2 Ls EK C0;lia) Cc Mg) as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 fold P in Rw1. rewrite Len in Rw1.
 assert (Mb0:markerAt 2 C<=P0K k).
 { exact (proj1 (proj2 (lin3w14_rewind.root_sweep k K7 Lm First))). }
 set (L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) in *.
 assert (Lq:L<=q) by lia.
 destruct (root_walk_19 k U (exitF x) (w+L-(match x with XV=>1 | _=>0 end)) e1 K7 Lm First
   ltac:(clear -Sz Mu4 EK Big Lm;destruct x;lia)
   ltac:(fold P q C L;rewrite EL;clear -Sz M1 M2 Mb0 Lq Ls EK C0;destruct x;cbn [exitF];lia) Rw1)
   as (Cq & Mb & _ & o3 & l3 & e & y & Path & End & Y & I3).
 fold P C q L in End,Y,Cq.
 split;[exact Cq|].
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact End|].
 split;[clear -Y Sz Lm;destruct x;cbn [exitF] in Y;lia|].
 split;[clear -Y Sz Lm Mb0;destruct x;cbn [exitF] in Y;lia|].
 rewrite I,I2,I3. reflexivity.
Qed.
