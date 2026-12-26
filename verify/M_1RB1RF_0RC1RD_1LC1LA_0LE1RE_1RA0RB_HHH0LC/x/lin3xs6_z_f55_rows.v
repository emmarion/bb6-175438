(* lin3xs6_z_f55_rows: lin3f55_rows WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f55_rows. *)
From L3 Require lin3e20_zone lin3e257_budget lin3e41_tow lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e725_tag lin3f10_guard lin3xs6_z_f10_guard lin3f26_generic lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f54_fee.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e695_drop.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e725_tag.
From L3 Require Import lin3e257_budget lin3f26_generic.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e716_iter lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e725_tag.
From L3 Require Import lin3e257_budget lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3f54_fee.
From L3 Require Import lin3f55_rows.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Definition rowGuard2 mg d r u m (v:lin3e257_budget.fields) fr lo hi :=
 let P:=dP d in let t:=m-u in let h:=u/2 in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+2) /\ 128<=P /\ linedUp d /\
 (0<t -> paidOK d r u /\ midOK d r u /\ leanOK d r u) /\
 row_guards d r u h t /\ pricesFit d r m c /\
 (0<t -> afterGaps fr c<>FV) /\
 botGuard2 P (midFront fr c t) v /\
 64<=lo /\ Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m /\ hi+rowGrow d r u m+3<=limit P.
