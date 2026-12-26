(* lin3xs6_z_x48_gstop: lin3x48_gstop WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x48_gstop. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e37_lean lin3e38_lvl lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e730_pass lin3e786_fields lin3e786_switch lin3e787_seed lin3e787_visit lin3e93_sweep lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f79_base lin3f80_f24_pass lin3xs6_z_f80_f24_pass lin3v19_hbot lin3xs6_z_v19_hbot lin3w14_rewind lin3xs6_z_w14_rewind lin3w14_stop lin3xs6_z_w14_stop lin3x04_pass lin3xs6_z_x04_pass.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e259_index lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e715_saved lin3e695_law lin3e671_law lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_fields lin3e786_switch lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e730_pass lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e712_rest lin3e786_fields lin3e787_visit lin3e730_pass lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e112_join lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e716_iter lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e695_law lin3e786_fields lin3e715_saved lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e730_pass lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e695_law lin3e705_end.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e716_iter lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3x04_pass lin3xs6_z_x04_pass lin3w14_stop lin3xs6_z_w14_stop.
From L3 Require Import lin3x48_gstop.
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
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Definition trailExitG n (TD:tdT) (hh cb:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear h a t g R Fb,
  TD rear h a t g R -> (L6K k<=g)%N ->
  h=hh /\ exists e w c x obj len,
   lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ exitAt x 18 (p4 (upperP k)) w c e /\ (c=3 \/ x=XK /\ c=5) /\
   turnsLeft (S n) h*(PK k+3)+cb+1<=w<=turnsLeft (S n) h*(PK k+3)+cb+2+P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
    =obj (den (trailRuns (previousGaps k q) rear) 0inf).
Definition childStopTG n (TD:tdT) (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 forall U h a t g R Fb,
  TD (lastRear k U) h a t g R -> (L6K k<=g)%N ->
  h=hh /\ C<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\
   (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) /\
   turnsLeft m' h*(PK k+3)+S (q-C)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-C)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (rootBottom k U) 0inf).
Theorem stopT_of_exitG n (TD:tdT) hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k (lin3e671_law.rootDate k) ->
 trailExitG n TD hh cb -> 4<=turnsLeft (S n) hh ->
 childStopTG n TD hh cb.
Proof.
 intros k q K7 C0 Lm First Ex U4. unfold childStopTG. cbv zeta. fold k q.
 intros U h a t g R Fb Tdh Pay.
 destruct (Ex _ h a t g R Fb Tdh Pay) as (Eh & e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 fold k q in Run,Mg,Sz,I.
 split;[exact Eh|].
 rewrite <-Eh in U4.
 set (uu:=turnsLeft (S n) h) in *. set (P:=upperP k) in *. set (C:=lin3e671_law.rootDate k) in *.
 pose proof (turns_small n h) as U1. fold k uu in U1.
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
Definition childStopHG n (TD:tdT) (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 forall U h a t g R Fb u m base,
  seedAt k U=(u,m,base) -> TD (lastRear k U) h a t g R -> (L6K k<=g)%N ->
  h=hh /\ lin3e671_law.rootDate k<=u /\ u<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den base 0inf).
Theorem stopH_of_TG n (TD:tdT) hh cb :
 let k:=level n in
 rootFirst k (lin3e671_law.rootDate k) -> ~tightRoot k -> childStopTG n TD hh cb -> childStopHG n TD hh cb.
Proof.
 intros k First Nt Pass. unfold childStopHG. cbv zeta. fold k.
 intros U h a t g R Fb u m base Seed Tdh Pay.
 unfold seedAt in Seed. cbv zeta in Seed.
 destruct (first_dec k (lin3e671_law.rootDate k)) as [X|NF];[|contradiction].
 injection Seed as Eu _ <-. rewrite <-Eu.
 destruct (Pass U h a t g R Fb Tdh Pay) as (Eh & Cq & e & y & obj & len & Run & [Rw|[Ti _]] & Low & Up & I);[|contradiction].
 split;[exact Eh|]. split;[exact (le_n _)|]. split;[exact Cq|].
 exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|]. split;[exact Low|]. split;[exact Up|exact I].
Qed.
Theorem child_bottomHG n (TD:tdT) hh rc c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 33<=c0<=4*PK k+9 -> childStopHG n TD hh c0 -> childRootH n rc c0 ->
 TD (lastRear k U) h a t g R -> (L6K k<=g)%N ->
 h=hh /\ C<q /\
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2 /\ baseH n h+c0+rc<=y<=baseH n h+c0+3+2*P0K k+rc) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (secondOut k C U) 0inf).
Proof.
 intros m' k q C P K7 C0 Pass (First & Rc & Root) Tdh Pay.
 destruct (seedAt k U) as [[u m] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m base Seed Tdh Pay) as (Eh & Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold m' k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft m' h) in *.
 pose proof (turns_small n h) as U1. fold m' k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 unfold seedAt in Seed. cbv zeta in Seed. fold k C in Seed.
 destruct (first_dec k C) as [X|NF];[|contradiction].
 injection Seed as Eu _ <-.
 rewrite <-Eu in Low,Up,Lt,Tq.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1. change (976<=P) in F1.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (E2:2*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Ylo:2*P+39<=y) by (clear -Low E2 EP F1 C0;lia).
 assert (Yhi:y+3*P+12<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   clear -Up M1 M2 EP EK C0. nia. }
 assert (Low2:S (q-C)*(P+3)+c0<=y) by (clear -Low;lia).
 destruct (Root U y e Ylo Low2 Yhi Rw) as (o2 & l2 & e2 & Path & Mg & I2).
 fold k q C P in Mg,I2.
 change (2*P+6<=rc<=3*P+7) in Rc.
 split;[exact Eh|]. split;[exact Lt|].
 exists e2,(y+rc). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Mg|].
 split;[split;[clear -Ylo Yhi Rc;lia|unfold baseH;fold k q C P m' uu;clear -Low Up;lia]|]. rewrite I,I2. reflexivity.
Qed.
Local Opaque rearAfter horizonX.
Local Transparent secondOut.
Theorem child_secondHG n (TD:tdT) hh rc c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 7<=k -> 33<=c0<=4*PK k+9 -> childStopHG n TD hh c0 -> childRootH n rc c0 -> secondToll k=true ->
 TD (lastRear k U) h a t g R -> (L6K k<=g)%N ->
 h=hh /\
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2+m/2 /\ baseH n h+c0+rc<=y<=baseH n h+c0+3+2*P0K k+rc+m/2) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (rearAfter d r2 x (x/2) (S (m-x)) (rowBase k U)) 0inf).
Proof.
 intros m' k q C P d r2 m x K7 C0 Pass Root Toll Tdh Pay.
 destruct (child_bottomHG n TD hh rc c0 U h a t g R Fb K7 C0 Pass Root Tdh Pay)
   as (Eh & Lt & e & y & obj & len & Run & Mg & ((Ylo & Yhi) & Yc & Yu) & I).
 fold m' k q C P in Run,Mg,Ylo,Yhi,I,Lt.
 assert (Cq:C<=P0K k) by (pose proof (last_small k) as Ls;fold q in Ls;lia).
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y+m<=limit (Pnx P)).
 { clear -Yhi Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 assert (Y64:64<=y) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1;change (976<=P) in F1;lia).
 destruct (lin3xs6_z_f80_f24_pass.second_gaps 21 k C y e ltac:(lia) K7 Y64 Lim Mg) as (o2 & l2 & e2 & Path & Mg2 & Wm & I2).
 fold d r2 m x in Mg2,Wm,I2.
 split;[exact Eh|].
 exists e2,(y+wideMarker d r2 m). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Mg2|].
 split;[split;[clear -Ylo Yhi Wm;lia|fold k P in Yc,Yu;clear -Yc Yu Wm;lia]|]. rewrite I. unfold secondOut. cbv zeta. rewrite Toll. rewrite I2. reflexivity.
Qed.
