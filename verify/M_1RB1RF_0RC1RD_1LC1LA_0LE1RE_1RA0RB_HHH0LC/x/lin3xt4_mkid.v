From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e504_hist lin3e659_bound lin3e671_law lin3e696_law lin3e699_guard lin3e699_pin lin3e705_end lin3e707_token lin3e714_train lin3e715_saved lin3e716_iter lin3e787_stop lin3e787_visit lin3e83_law lin3f01_guard lin3f16_older lin3f18_sweep lin3f79_base lin3f80_f17_row lin3i09_last lin3v04_band lin3v08_fold lin3v15_turn lin3v19_hbot lin3x04_exits lin3x04_pass lin3x04_seed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e696_law lin3e671_law lin3e787_visit lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3e699_pin lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
From L3 Require Import lin3e705_end lin3f01_guard lin3e659_bound lin3e716_iter lin3e787_visit lin3e504_hist lin3e714_train lin3e707_token lin3f16_older lin3e696_law lin3e715_saved lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3f16_older.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
From L3 Require Import lin3v19_hbot lin3x04_pass lin3x04_exits.
Local Open Scope nat_scope.
From L3 Require lin3xd9_pass lin3h96_series lin3e700_space lin3f01_site lin3f01_enter lin3e36_res lin3e368_origin lin3e91_chain lin3w37_stop lin3xs4_kid lin3xs4_stop lin3f02_last lin3f02_site lin3w23_marker lin3e93_sweep.
From L3 Require Import lin3e37_lean lin3e93_sweep lin3e108_l1s lin3e712_rest lin3xt6_core lin3xt6_route lin3xt4_mband lin3xt4_msite lin3xt4_mtrail lin3xt4_mread lin3xt4_mroute.
Local Open Scope nat_scope.
(* lin3xt4_mkid: CHILD, CrossTwo, FULL MERGE as a stop part (lin3xs4_kid.KidStop), root case with seedGap (First, Void, Occupied date even...).
   landStop: any child landing on K1 1 with residue 3 is a stop (lin3x04_stop.stop_of_exit without its `mode`).  Sizes: those of CrossThree, (20+4q, 3*PK+8).  Mentions the old base (margin). *)
Definition landExit n hh cb (e:sst) : Prop := let k:=level n in exists w,lin3e714_reserve.margin 18 (p4 (upperP k)) K1 1 w 3 e /\
 turnsLeft (S n) hh*(PK k+3)+cb+1<=w<=turnsLeft (S n) hh*(PK k+3)+cb+2+P0K k.
Definition landTail n hh cb : list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop := fun U h a t g R=>let k:=level n in let q:=lastTurn k in
 h=hh /\ forall Fb,kidLand n Fb h a t g R (landExit n hh cb) (trailRuns (previousGaps k q) (lastRear k U)).
Theorem landStop n hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k -> 4<=turnsLeft (S n) hh ->
 lin3w37_stop.childStopX n (landTail n hh cb) hh cb.
Proof.
 intros k q K7 C0 Lm Choice Gap U4. unfold lin3w37_stop.childStopX. cbv zeta. fold k q.
 intros U h a t g R Fb u m base Seed TD Pay.
 destruct TD as (Eh & Ld). destruct (Ld Fb) as (e0 & o1 & l1 & Run & (w & Mg & Sz) & I).
 set (x:=XK). set (c:=3) in *. assert (Cc:c=3 \/ x=XK /\ c=5) by (left;reflexivity). change (exitAt x 18 (p4 (upperP k)) w c e0) in Mg.
 cbv zeta in I. fold k q in Run,Mg,Sz,I.
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K7 Lm Choice Gap Seed) as (Root & Lt & Mb & Sw).
 fold q in Lt,Sw.
 split;[exact Root|]. split;[exact Lt|].
 rewrite <-Eh in *.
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
 destruct (older_front k q (lastRear k U) x w c e0 K7 ltac:(rewrite Len;exact Lm) ltac:(lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 Oc Q2 Ls EK C0;lia) Cc Mg) as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 fold P in Rw1. rewrite Len in Rw1.
 set (L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) in *.
 assert (Lq:L<=q) by lia.
 destruct (lin3f80_f17_row.rewind_c 19 k u m (S (q-u)) ltac:(lia) K7 Root Sw (exitF x) (w+L-(match x with XV=>1 | _=>0 end)) e1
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
Section Kid.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Bd : mergeWide k q.
Hypothesis Cs : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo.
Theorem merged_site_kid : lin3w37_stop.siteLawX n (landTail n (20+4*q) (3*PK k+8)).
Proof.
 intros U c Site. assert (K:7<=k) by (clear -Ek;lia).
 destruct (lin3xs4_stop.site_ordinary n U c Site) as (Test & Sel). cbv zeta in Test,Sel. rewrite Cs in Test,Sel.
 destruct (lin3f02_site.four_single n K4) as (E & One).
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;lia)) as U20. cbv zeta in U20.
 pose proof (lin3xd9_pass.merged_turns n z Ek) as U7. cbv zeta in U7.
 destruct (merged_stop_route n q (route_child n K K4) _ c K Room Cnt U7 Test Bd Sel) as (dst & R & Run & At & Ld).
 cbv zeta in At,Ld.
 destruct (lin3f01_site.turn_facts n q Room) as (_ & _ & _ & I0 & _).
 destruct (lin3f01_site.index_facts k (18+4*q) 1 I0) as (_ & A4 & X & _).
 replace (18+4*q+1) with (S (18+4*q)) in X,A4 by (clear;lia).
 set (h:=S (18+4*q)) in *. set (a:=lin3f01_enter.trailIndex k h) in *. set (t:=S (3+2*(q+2))) in *.
 assert (Xs:lin3e368_origin.firstIndex false (S h)=lin3e36_res.i0K k+(a+2)) by (clear -X;unfold lin3e368_origin.firstIndex in *;lia).
 assert (Ns:2*S h+4<=lin3e137_cnt.cntA (S n) false) by (clear -Cnt;unfold h;lia).
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (S h) (a+2) t _ R dst E One Xs Ns At) as (mid & P & F).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists (S h),(a+2),t,(L6K k),R. split;[|split;[exact (N.le_refl _)|exact F]].
 split;[unfold h;clear;lia|]. intros Fb. cbv zeta.
 destruct (Ld Fb) as (e & o & l & St & Mg & Eq). exists e,o,l. split;[exact St|]. split;[|exact Eq].
 unfold landExit. cbv zeta. unfold mergeP in Mg. eexists. split;[exact Mg|].
 assert (N0:2*h+4<=lin3e137_cnt.cntA (S n) false) by (clear -Ns;lia).
 assert (U2:2<=turnsLeft (S n) h) by (apply (Nat.le_trans 2 7);[clear;lia|exact U7]).
 pose proof (turns_next (S n) h U2) as Tn. replace (S h) with (20+4*q) in Tn by (unfold h;clear;lia).
 assert (Ts:tailSeed (S n)=1) by (unfold tailSeed;rewrite E,One;reflexivity).
 pose proof (lin3h96_series.count_smallO false n) as Cm. cbv zeta in Cm.
 unfold mergeW. cbn [rt_w rt_x rt_f route_child route_kid extraX offX]. rewrite Ts,Tn.
 set (uu:=turnsLeft (S n) h) in *. assert (Uu:uu=S (uu-1)) by (clear -U2;lia). 
 assert (Om:lin3f11_walk.offM false uu<=2) by (unfold lin3f11_walk.offM;destruct (Nat.even uu);clear;lia).
 replace (uu*(PK k+3)) with ((uu-1)*(PK k+3)+(PK k+3)) by (rewrite Uu at 2;rewrite Nat.mul_succ_l;reflexivity).
 assert (T8:t<=P0K k) by (clear -Cm Cnt;unfold t;lia).
 assert (T9:8<=t) by (clear;unfold t;lia).
 clear -Om T8 T9. lia.
Qed.
Theorem kid_merged : (64<=pK k)%Z -> rootCase k (lin3e671_law.rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n (20+4*q) (3*PK k+8).
Proof.
 intros Pk RC Sg. assert (K:7<=k) by (clear -Ek;lia).
 split. { split;[|clear;lia]. destruct (lin3e707_token.large_scale k ltac:(clear -K;lia)) as (Big & _). unfold PK. clear -Big. lia. }
 exists (landTail n (20+4*q) (3*PK k+8)). split;[exact merged_site_kid|].
 exact (landStop n (20+4*q) (3*PK k+8) K ltac:(clear;lia) (lin3w23_marker.last_marker k K Pk) RC Sg (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;lia))).
Qed.
End Kid.
