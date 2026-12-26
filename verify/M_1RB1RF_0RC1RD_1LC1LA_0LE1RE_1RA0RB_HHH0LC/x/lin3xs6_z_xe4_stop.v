(* lin3xs6_z_xe4_stop: lin3xe4_stop WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xe4_stop. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xe4_site lin3xe4_layers lin3x05_child lin3xs6_z_x05_child lin3b2_rle lin3e107_cfold lin3e108_l1s lin3e112_cls lin3e112_join lin3e121_ind lin3e202_path lin3e20_zone lin3e218_space lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e37_lean lin3e38_lvl lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e584_row lin3e626_kind lin3e653_start lin3e659_bound lin3e663_drift lin3e663_rate lin3e668_law lin3e669_origin lin3e671_law lin3e690_price lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e719_rewind lin3e729_caller lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e786_test lin3e91_chain lin3e93_sweep lin3e9_unit lin3f01_site lin3f02_site lin3f07_class lin3f07_parent lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f28_entry lin3f29_class lin3f29_tail lin3f30_class lin3f30_ten lin3f31_ten lin3xs6_z_f31_ten lin3f34_entry lin3f40_gap lin3f40_pay lin3xs6_z_f40_pay lin3f44_endv lin3f45_class lin3f49_data lin3f49_tail lin3f58_rear lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f79_base lin3f80_f17_row lin3xs6_z_f80_f17_row lin3f80_f74_low lin3xs6_z_f80_f74_low lin3f81_top lin3xs6_z_f81_top lin3f83_kind lin3xs6_z_f83_kind lin3f84_kind lin3xs6_z_f84_kind lin3f85_top lin3xs6_z_f85_top lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3i30_ice lin3i30_top lin3xs6_z_i30_top lin3r_rules lin3v17_cstep lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_cap lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_rowt lin3xs6_z_v23_rowt lin3v23_size lin3w07_pair lin3xs6_z_w07_pair lin3x04_exits lin3xs6_z_x04_exits lin3x04_pass lin3xs6_z_x04_pass lin3x04_size lin3x05_face lin3xs6_z_x05_face lin3x05_guard lin3xs6_z_x05_guard lin3x05_one lin3x05_site lin3x05_word lin3xs6_z_x05_word lin3z07_cap.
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
From BusyCoq Require Import Individual62 ES_v3.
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
Import ListNotations.
From L3 Require Import lin3f29_tail lin3f30_ten lin3f34_entry lin3f31_ten lin3xs6_z_f31_ten lin3f49_tail lin3f49_data lin3e584_row lin3f30_class lin3e786_switch lin3e786_test lin3e705_end lin3e112_cls.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e663_drift lin3e663_rate lin3f58_rear lin3f34_entry lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry lin3f40_pay lin3xs6_z_f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f49_data lin3f58_rear lin3f27_link lin3xs6_z_f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f31_ten lin3xs6_z_f31_ten lin3f85_top lin3xs6_z_f85_top lin3i30_top lin3xs6_z_i30_top lin3v17_cstep lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3x04_pass lin3xs6_z_x04_pass lin3x04_exits lin3xs6_z_x04_exits.
From L3 Require Import lin3xe4_stop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation missRear := lin3xe4_site.missRear.
Definition childStopM n mode (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let u:=S (rootDate k) in
 forall B h a t g R Fb,
  tailData n q (missRear k B) mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (B) 0inf).
Theorem stop_of_exitM n mode hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootDate k mod 2=1 -> early k -> lin3x05_child.occGap k ->
 trailExit n mode hh cb -> 4<=turnsLeft (S n) hh ->
 childStopM n mode hh cb.
Proof.
 intros k q K7 C0 Lm Odd XA Gap Ex U4. unfold childStopM. cbv zeta. fold k q.
 set (u:=S (rootDate k)). intros B h a t g R Fb TD Pay.
 destruct (Ex _ h a t g R Fb TD Pay) as (Eh & e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 fold k q in Run,Mg,Sz,I.
 destruct (miss_sweep k K7 Lm Odd XA Gap) as (Lt & Mb & Sw). set (m:=markerAt 2 (S (rootDate k))) in *.
 fold u in Lt,Sw. fold q in Lt,Sw. assert (Root:rootDate k<=u) by (unfold u;lia).
 split;[exact Eh|].
 rewrite <-Eh in U4.
 set (uu:=turnsLeft (S n) h) in *. set (P:=upperP k) in *.
 pose proof (turns_small n h) as U1. fold k uu in U1.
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
 destruct (older_front k q (missRear k B) x w c e0 K7 ltac:(rewrite Len;exact Lm) ltac:(lia)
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
 rewrite I,I2. unfold lin3xe4_site.missRear. cbv zeta. fold u m q. rewrite I3. reflexivity.
Qed.
