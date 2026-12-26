From L3 Require lin3e514_deficit lin3e555_age lin3e614_lift lin3e614_tower.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e514_deficit lin3e555_age.
Import ListNotations.
From L3 Require Import lin3e614_tower lin3e614_lift.
Local Open Scope nat_scope.
Local Opaque resumeAt lin3e578_head.rootCall lin3e525_bridge.freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate.
Definition linkedReturn k z v :=
 resumeAt k 125 z /\ canGrow v 2 (upstairs k) (ageBase k) 125 (List.tl z).
