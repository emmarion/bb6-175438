(* lin3xs6_z_x04_stop: lin3x04_stop WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x04_stop. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e504_hist lin3e659_bound lin3e671_law lin3e696_law lin3e699_guard lin3e699_pin lin3e705_end lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e787_stop lin3e787_visit lin3e83_law lin3f01_guard lin3f16_older lin3xs6_z_f16_older lin3f18_sweep lin3f79_base lin3f80_f17_row lin3xs6_z_f80_f17_row lin3i09_last lin3v04_band lin3v08_fold lin3xs6_z_v08_fold lin3v15_turn lin3xs6_z_v15_turn lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_exits lin3xs6_z_x04_exits lin3x04_pass lin3xs6_z_x04_pass lin3x04_seed.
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
From L3 Require Import lin3e705_end lin3f01_guard lin3e659_bound lin3e716_iter lin3e787_visit lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e715_saved lin3f18_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_pass lin3xs6_z_x04_pass lin3x04_exits lin3xs6_z_x04_exits.
From L3 Require Import lin3x04_stop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Theorem stop_of_exit n mode hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 trailExit n mode hh cb -> 4<=turnsLeft (S n) hh ->
 childStopH n mode hh cb.
Proof.
 intros k q K7 C0 Lm Choice Gap Ex U4. unfold childStopH. cbv zeta. fold k q.
 intros U h a t g R Fb u m base Seed TD Pay.
 destruct (Ex _ h a t g R Fb TD Pay) as (Eh & e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 fold k q in Run,Mg,Sz,I.
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K7 Lm Choice Gap Seed) as (Root & Lt & Mb & Sw).
 fold q in Lt,Sw.
 split;[exact Eh|]. split;[exact Root|]. split;[exact Lt|].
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
Theorem child_stop_merge n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3v04_band.fullBand k q -> rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n MergeTwo (20+4*q) (3*PK k+8).
Proof.
 intros k q Ek K4 B Choice Gap. assert (K7:7<=k) by lia.
 pose proof (turns_any n z (20+4*q) Ek (le_n _)) as U4.
 refine (stop_of_exit n MergeTwo (20+4*q) (3*PK k+8) K7 ltac:(fold k;lia) _ Choice Gap (merge_exit n K7 K4 B U4) U4).
 apply (lin3i09_last.two_marker k q K7 eq_refl).
 pose proof (proj1 B) as X. cbv zeta in X.
 assert (M0:(0<=lin3e699_pin.measured k q)%Z).
 { destruct (Z_le_gt_dec 0 (lin3e699_pin.measured k q)) as [H|H];[exact H|].
   pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). exfalso. destruct B as [_ B2]. cbv zeta in B2. lia. }
 lia.
Qed.
Theorem child_stop_one n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> chooseStop k q=CrossOne -> tailArith k q CrossOne ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 Stop Ar Lm Choice Gap. assert (K7:7<=k) by lia.
 pose proof (turns_any n z (18+4*q) Ek ltac:(fold k q;lia)) as U4.
 exact (stop_of_exit n CrossOne (18+4*q) (PK k+4) K7 ltac:(fold k;lia) Lm Choice Gap (one_exit n K7 K4 Stop Ar U4) U4).
Qed.
