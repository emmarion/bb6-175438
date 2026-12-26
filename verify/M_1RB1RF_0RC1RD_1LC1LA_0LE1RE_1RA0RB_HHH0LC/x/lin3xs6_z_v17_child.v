(* lin3xs6_z_v17_child: lin3v17_child WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v17_child. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e437_six lin3e554_source lin3e653_start lin3e668_law lin3e671_law lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e729_caller lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f17_row lin3xs6_z_f17_row lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f79_base lin3i24_top lin3xs6_z_i24_top.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e223_place lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3e671_law lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e668_law lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e729_slots.
From L3 Require Import lin3e729_slots lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e223_place.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e716_iter lin3e714_train lin3xs6_z_e714_train lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e668_law.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e729_slots lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e729_caller lin3e716_iter lin3f27_fold lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3i24_top lin3xs6_z_i24_top.
From L3 Require Import lin3v17_child.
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
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt.
Local Open Scope nat_scope.
Definition childSecond n mg3 fr3 : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in let v:=returnFields d r2 x in
 let lo:=4*P+45 in let hi:=limit P+P+2+m/2 in
 rOK mg3 /\
 forall q s,lo<=q<=hi -> lin3xs6_z_f17_row.rowAt 21 P2 true q 3 s ->
  exists obj len e q',lin3f79_base.StepOKL s obj len e /\
   frontAt mg3 (Pnx P2) fr3 q' e /\
   q+T*(P2+3)<=q'<=q+T*(P2+3)+x/2+3*P2+10 /\
   forall Tt,den (rearAfter d r2 x (x/2) T (slotRuns P2 v Tt)) 0inf=obj (den Tt 0inf).
Theorem child_second_fee n :
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in let v:=returnFields d r2 x in
 let lo:=4*P+45 in let hi:=limit P+P+2+m/2 in
 bodyGuard2 21 d r2 x T v lo hi -> childSecond n (21+botMg v)%Z (botFront lin3f27_link.FE v).
Proof.
 intros k C P d r2 m x T v lo hi Bg. unfold childSecond. cbv zeta. fold k C P d r2 m x v lo hi.
 split;[pose proof (botMg_bound v);unfold rOK;lia|].
 intros q s Q M.
 destruct (body_link2 21 d r2 x (m-x) v true lo hi q s Bg Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
 exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
Qed.
