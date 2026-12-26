(* lin3xs6_z_f31_ten: lin3f31_ten WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f31_ten. *)
From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e257_budget lin3e525_tick lin3e572_start lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e739_pay lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f31_pair lin3xs6_z_f31_pair.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e105_skel lin3e227_upper lin3e525_tick lin3e714_train lin3xs6_z_e714_train lin3e715_saved.
Import ListNotations.
From L3 Require Import lin3e715_saved.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e257_budget lin3e105_skel.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e525_tick.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e714_train lin3xs6_z_e714_train lin3e715_saved.
From L3 Require Import lin3e105_skel lin3e257_budget lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e739_pay lin3e572_start lin3e525_tick lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3f31_pair lin3xs6_z_f31_pair.
From L3 Require Import lin3f31_ten.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Local Open Scope nat_scope.
Definition tenGuard1 (mg:Z) D fr (w:list lev) lo hi fr10 bd yhi : Prop :=
 let C:=Pnx D in
 exists gs G oa ob u,
  w=(gs++[G],oa,ob)::singleton C u /\
  rOK mg /\ rOK (mg+3) /\ 128<=D /\ 64<=lo /\
  botRoom D (0,G,oa,ob) ((lo+length gs-gapAdj fr (length gs))-Z.to_nat (mg-536870912)) /\
  Z.to_nat (mg-536870910)+(C+38)<=lo+length gs-gapAdj fr (length gs)+botLow D (0,G,oa,ob) /\
  hi+length gs+3*D+12<=limit D /\ hi+length gs+3*D+C+10<=limit C /\
  hi+length gs+3*D+C+13<=yhi /\
  Forall (taggedGap D) gs /\
  botGuard1 D (afterGaps fr (length gs)) (0,G,oa,ob) /\
  botFront (afterGaps fr (length gs)) (0,G,oa,ob)=fr10 /\ fr10<>FV /\
  looseBand C (Z.to_N (u-tollL C)) /\ rN (Z.to_N (u-tollL C))=bd.
