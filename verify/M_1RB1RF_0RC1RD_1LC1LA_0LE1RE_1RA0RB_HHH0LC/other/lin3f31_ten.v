From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e257_budget lin3e525_tick lin3e572_start lin3e714_train lin3e715_saved lin3e739_pay lin3f10_guard lin3f27_link lin3f31_pair.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e105_skel lin3e227_upper lin3e525_tick lin3e714_train lin3e715_saved.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e715_saved.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e257_budget lin3e105_skel.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e525_tick.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e714_train lin3e715_saved.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e105_skel lin3e257_budget lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3e739_pay lin3e572_start lin3e525_tick lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3f31_pair.
Local Open Scope nat_scope.
Definition botGuard1 P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | Some y,Some g => fr=F1 /\ G=sixGap P /\ feeOK1 P y /\ wordOK P g
 | _,_ => botGuard P fr v
 end.
Definition botRoom P (v:lin3e257_budget.fields) q :=
 let '(_,_,a,b):=v in match a,b with Some _,Some _=>P+40<=q | _,_=>Pnx P+36<=q end.
Definition botLow P (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in match a,b with Some _,Some _=>3*P+9 | _,_=>0 end.
Lemma botRoom_weak P v q : Pnx P+36<=q -> botRoom P v q.
Proof. destruct v as [[[n G] [y|]] [g|]];unfold botRoom,Pnx;lia. Qed.
Lemma botRoom_mono P v q q' : q<=q' -> botRoom P v q -> botRoom P v q'.
Proof. destruct v as [[[n G] [y|]] [g|]];unfold botRoom;lia. Qed.
Definition tenGuard1 (mg:Z) D fr (w:list lev) lo hi fr10 bd yhi : Prop :=
 let C:=Pnx D in
 exists gs G oa ob u,
  w=(gs++[G],oa,ob)::singleton C u /\
  rOK mg /\ rOK (mg+3) /\ 128<=D /\ 64<=lo /\
  botRoom D (0,G,oa,ob) (lo+length gs-gapAdj fr (length gs)) /\
  C+38<=lo+length gs-gapAdj fr (length gs)+botLow D (0,G,oa,ob) /\
  hi+length gs+3*D+12<=limit D /\ hi+length gs+3*D+C+10<=limit C /\
  hi+length gs+3*D+C+13<=yhi /\
  Forall (taggedGap D) gs /\
  botGuard1 D (afterGaps fr (length gs)) (0,G,oa,ob) /\
  botFront (afterGaps fr (length gs)) (0,G,oa,ob)=fr10 /\ fr10<>FV /\
  looseBand C (Z.to_N (u-tollL C)) /\ rN (Z.to_N (u-tollL C))=bd.
