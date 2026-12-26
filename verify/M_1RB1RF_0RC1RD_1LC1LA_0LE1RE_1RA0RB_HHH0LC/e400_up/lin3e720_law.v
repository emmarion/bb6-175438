From L3 Require lin3e223_place lin3e288_reserve lin3e505_pay lin3e507_seq lin3e525_tick lin3e549_second lin3e557_fields lin3e668_law lin3e716_fields lin3e720_second.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e223_place lin3e668_law lin3e549_second lin3e557_fields lin3e716_fields.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e720_second lin3e288_reserve lin3e505_pay lin3e507_seq.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape lin3e558_idle.rootStock.
Local Opaque secondTail.
Local Open Scope nat_scope.
Definition placed k u := fee k (rootAge u).
Definition merged k u :=
 let d:=rootAge u in save (upperP k) (Z.to_N (normalGap k u))
    (exitPay k (2*d) d) (exitPay k (2*d+1) (S d)).
Definition bothRear k C B :=
 let u:=S (finalCall C) in
 originalRear k (sixGap (upperP k)) (Some (placed k u)) (Some (merged k u))
    (secondTail k C B).
Local Opaque fee save normalGap exitPay sixGap.
