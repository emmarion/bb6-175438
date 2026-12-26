From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e257_measured lin3e504_hist lin3e671_law lin3e703_shift lin3e712_rest lin3e716_iter lin3e716_seed lin3e91_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e257_measured lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e716_seed lin3e91_chain lin3e703_shift lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter rootSeed.
Definition rootRear k q T :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 exists u m B,rootSeed k C u m B /\ u<q /\
 T=rearAfter d r u m (S (q-u)) B.
Definition upWith n q T c :=
 upperArrival n (Fb1R (S n)) (S q)
   (den (trailRuns (previousGaps (level n) q) T) 0inf) c.
