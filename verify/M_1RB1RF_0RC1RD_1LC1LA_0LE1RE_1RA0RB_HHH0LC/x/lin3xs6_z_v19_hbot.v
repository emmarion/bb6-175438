(* lin3xs6_z_v19_hbot: lin3v19_hbot WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v19_hbot. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e38_lvl lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e730_pass lin3e786_fields lin3e786_switch lin3e787_seed lin3e787_stop lin3e787_visit lin3e93_sweep lin3f01_guard lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f18_sweep lin3f79_base lin3f80_f23_bottom lin3xs6_z_f80_f23_bottom lin3f80_f24_pass lin3xs6_z_f80_f24_pass lin3i24_root lin3xs6_z_i24_root lin3v17_cbot lin3xs6_z_v17_cbot lin3v19_ctwo lin3xs6_z_v19_ctwo.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_fields lin3e787_visit lin3e730_pass lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e716_iter lin3e787_seed lin3e787_visit lin3e714_train lin3xs6_z_e714_train lin3f11_child lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e696_law lin3e695_law lin3e786_fields lin3f18_sweep lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e730_pass lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3v19_hbot.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom secondOut.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom secondOut.
Local Open Scope nat_scope.
Definition childStopH n mode (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 forall U h a t g R Fb u m base,
  seedAt k U=(u,m,base) -> tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\ lin3e671_law.rootDate k<=u /\ u<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den base 0inf).
Definition childRootH n (rc c0:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rootFirst k C /\ 2*P+6<=rc<=3*P+7 /\
 forall U y e,
  2*P+39<=y -> S (q-C)*(P+3)+c0<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 21 (p4 (Pnx P)) K1 1 (y+rc) 3 e' /\
   den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Lemma stop_of_v17 n mode hh : lin3xs6_z_v17_cbot.childStop n mode hh -> childStopH n mode hh (4*PK (level n)+9).
Proof.
 unfold lin3xs6_z_v17_cbot.childStop,childStopH. cbv zeta. intros H U h a t g R Fb u m base Seed TD Pay.
 destruct (H U h a t g R Fb u m base Seed TD Pay) as (Eh & Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 split;[exact Eh|]. split;[exact Cu|]. split;[exact Lt|]. exists e,y,obj,len.
 split;[exact Run|]. split;[exact Rw|]. split;[clear -Low;lia|]. split;[clear -Up;lia|exact I].
Qed.
Theorem child_bottomH n mode hh rc c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 33<=c0<=4*PK k+9 -> childStopH n mode hh c0 -> childRootH n rc c0 ->
 tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
 h=hh /\ C<q /\
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2 /\ baseH n h+c0+rc<=y<=baseH n h+c0+3+2*P0K k+rc) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (secondOut k C U) 0inf).
Proof.
 intros m' k q C P K7 C0 Pass (First & Rc & Root) TD Pay.
 destruct (seedAt k U) as [[u m] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m base Seed TD Pay) as (Eh & Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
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
Theorem child_secondH n mode hh rc c0 U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 7<=k -> 33<=c0<=4*PK k+9 -> childStopH n mode hh c0 -> childRootH n rc c0 -> secondToll k=true ->
 tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
 h=hh /\
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  margin 21 (p4 (Pnx P)) K1 1 y 3 e /\
  (4*P+45<=y<=limit P+P+2+m/2 /\ baseH n h+c0+rc<=y<=baseH n h+c0+3+2*P0K k+rc+m/2) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (rearAfter d r2 x (x/2) (S (m-x)) (rowBase k U)) 0inf).
Proof.
 intros m' k q C P d r2 m x K7 C0 Pass Root Toll TD Pay.
 destruct (child_bottomH n mode hh rc c0 U h a t g R Fb K7 C0 Pass Root TD Pay)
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
Local Opaque secondOut.
Theorem child_stop_fourH n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n CrossFour (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Stop Ar Choice Gap.
 exact (stop_of_v17 n CrossFour _ (lin3xs6_z_v17_cbot.child_stop_four n K7 K4 Stop Ar Choice Gap)).
Qed.
Theorem child_stop_two n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 4<=turnsLeft (S n) (19+4*q) ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n CrossTwo (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4 Choice Gap. unfold childStopH. cbv zeta. fold k q.
 intros U h a t g R Fb u m base Seed TD Pay.
 assert (Eh:h=19+4*q).
 { pose proof TD as (_ & s0 & m0 & _ & Rest). cbv zeta in Rest. destruct Rest as (Hh & _). lia. }
 subst h.
 destruct (lin3xs6_z_v19_ctwo.child_at_seed_two n U _ a t g R Fb u m base K7 K4 Stop Ar U4 Choice Gap Seed TD Pay)
   as (e & y & obj & len & Run & Rw & Y & T1 & Sm & Mb & Root & Lt & Case & I).
 fold k q in Run,Rw,Y,Sm,Mb,Root,Lt,I.
 set (uu:=turnsLeft (S n) (19+4*q)) in *. set (b:=lastSide false uu) in *.
 pose proof (count_small n) as Cs. fold k in Cs.
 assert (OM:1<=offM false uu<=2) by (unfold offM;destruct (Nat.even uu);lia).
 split;[reflexivity|]. split;[exact Root|]. split;[exact Lt|].
 exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|].
 split;[clear -Y T1 OM;destruct b;lia|]. split;[clear -Y Sm Cs Mb OM U4;destruct b;lia|exact I].
Qed.
Theorem child_root_threeH n c0 :
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 32<=c0 -> rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q -> childRootH n (3*P+7) c0.
Proof.
 intros k q C P K7 C0 First L12 Ph Cq3. unfold childRootH. cbv zeta. fold k q C P. split;[exact First|]. split;[lia|].
 intros U y e Ylo Low Yhi Rw.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1. change (976<=P) in F1.
 assert (Y4:Pnx P+36<=y).
 { assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
   assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
   clear -Low E4 EP F1 C0. unfold Pnx. lia. }
 destruct (lin3xs6_z_i24_root.third_bottom 19 (p4 P) k U y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
   ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia) K7 L12 Ph Y4 Yhi Rw) as (obj & len & e' & Run & Mg & I).
 fold C P in Mg,I.
 exists obj,len,e'. split;[exact Run|]. split;[|exact I].
 replace (y+(3*P+7)) with (y+3*P+7) by lia. exact Mg.
Qed.
Theorem child_root_twoH n c0 :
 let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> rootFirst k C -> 12<=C -> C mod 4=2 -> childRootH n (2*P+6) c0.
Proof.
 intros k C P K7 First L12 Ph. unfold childRootH. cbv zeta. fold k C P. split;[exact First|]. split;[lia|].
 intros U y e Ylo Low Yhi Rw.
 assert (L2:y+(2*P+3)+1<=limit (2*P+1)).
 { clear -Yhi. unfold limit in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3xs6_z_f80_f23_bottom.second_bottom 19 (p4 P) k U y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
   ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia) K7 L12 Ph Ylo L2 Rw) as (obj & len & e' & Run & Mg & I).
 fold C P in Mg,I.
 exists obj,len,e'. split;[exact Run|]. split;[|exact I].
 replace (y+(2*P+6)) with (y+(2*P+3)+3) by lia. exact Mg.
Qed.
