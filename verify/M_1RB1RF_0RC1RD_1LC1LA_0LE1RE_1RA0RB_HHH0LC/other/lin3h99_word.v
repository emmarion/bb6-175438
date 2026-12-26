From L3 Require lin3e257_budget lin3e39_sz lin3e722_place lin3e723_intro lin3f27_link lin3h97_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e39_sz lin3e257_budget lin3e722_place lin3e723_intro lin3f27_link lin3h97_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition botGuardW P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,Some g => fr=FE /\ P mod 4=0 /\ priceA P G /\ priceB P g /\ ChSz P /\ residueB P g=3
 | _,_ => botGuardS P fr v
 end.
