(* lin3xs6_z_w07_low: lin3w07_low WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w07_low. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e437_six lin3e554_source lin3e653_start lin3e668_law lin3e671_law lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e714_train lin3xs6_z_e714_train lin3e786_switch lin3e787_visit lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3f55_rows lin3xs6_z_f55_rows lin3f79_base lin3f80_f55_rows lin3xs6_z_f80_f55_rows lin3v18_second lin3v19_hbot lin3xs6_z_v19_hbot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e223_place lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_switch.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e787_visit lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard lin3f01_site.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3f01_site lin3e112_join lin3e787_visit lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e705_end.
From L3 Require Import lin3f55_rows lin3xs6_z_f55_rows lin3f27_link lin3xs6_z_f27_link lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3w07_low.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Theorem child_second_low n mode hh rc c0 U h a t g R Fb lo hi :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=lin3v18_second.spentFields k in
 7<=k -> 33<=c0<=4*PK k+9 -> childStopH n mode hh c0 -> childRootH n rc c0 ->
 secondToll k=false -> x mod 2=0 ->
 lin3xs6_z_f55_rows.rowGuard2 21 d r2 (S x) (S m) v lin3f27_link.F1 lo hi ->
 lo<=4*P+45 -> limit P+P+2<=hi ->
 tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
 h=hh /\
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  frontAt (21+botMg v) (Pnx (Pnx P)) (rowFront d r2 (S x) (S m) v lin3f27_link.F1) y e /\
  baseH n h+c0+rc<=y<=baseH n h+c0+3+2*P0K k+rc+rowGrow d r2 (S x) (S m) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
Proof.
 intros m' k q C P d r2 m x v K7 C0 Pass Root Toll Ev G Lo Hi TD Pay.
 destruct (child_bottomH n mode hh rc c0 U h a t g R Fb K7 C0 Pass Root TD Pay)
   as (Eh & Lt & e & y & obj & len & Run & Mg & ((Ylo & Yhi) & Yc & Yu) & I).
 fold m' k q C P in Run,Mg,Ylo,Yhi,I,Lt.
 rewrite (lin3v18_second.second_low_even k C U Toll Ev) in I. fold d r2 x m v in I.
 destruct (lin3xs6_z_f80_f55_rows.row_link2 21 d r2 (S x) (S m) v lin3f27_link.F1 lo hi y e G ltac:(clear -Ylo Yhi Lo Hi;lia) Mg)
   as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
 split;[exact Eh|].
 exists e1,y1. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run1)|]. split;[exact M1|].
 split;[fold k P in Yc,Yu;clear -Yc Yu W1;lia|].
 rewrite I,D1. reflexivity.
Qed.
