From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e714_train lin3e729_slots lin3f10_guard lin3f27_link lin3f31_ten lin3f79_base lin3f80_f27_link lin3f80_f31_pair.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e714_train.
Import ListNotations.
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
From L3 Require Import lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train lin3e729_slots.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e729_slots.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e729_slots lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3f31_ten.
Local Open Scope nat_scope.
Theorem bottom_link1 mg P fr v q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> botGuard1 P fr v -> botRoom P v q -> q+3*P+12<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront fr v) q' e /\ q+botLow P v<=q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L G Q Lim H. destruct v as [[[n G0] a] b].
 destruct a as [y|],b as [g|];
  try (destruct (lin3f80_f27_link.bottom_link mg P fr _ q s R0 R2 L G Q Lim H) as (o & l & e & q' & Run & M & W & D);
       exists o,l,e,q';split;[exact Run|];split;[exact M|];split;[cbn [botLow];lia|exact D]).
 destruct G as (-> & -> & Fee & W).
 destruct (lin3f80_f31_pair.bottom_pair1 mg P y g q s R0 R2 L Fee W Q Lim H) as (o & l & e & Run & M & D).
 exists o,l,e. exists (q+3*P+9). split;[exact Run|]. split;[exact M|]. split;[cbn [botLow];lia|exact D].
Qed.
