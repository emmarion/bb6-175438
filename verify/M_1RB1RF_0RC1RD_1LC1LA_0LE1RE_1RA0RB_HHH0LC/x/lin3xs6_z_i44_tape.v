(* lin3xs6_z_i44_tape: lin3i44_tape WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i44_tape. *)
From BusyCoq Require BB62 Individual62.
From L3 Require lin3b2_rle lin3i03_meter lin3i42_link lin3xs6_z_i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3i42_link lin3xs6_z_i42_link lin3i03_meter.
From L3 Require Import lin3i44_tape.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition atGM (M:Z) n mg P (f:gfront) q (R:list run) (c:Q*tape) : Prop :=
 metAt M n (stateG mg P f q) (den R) c.
