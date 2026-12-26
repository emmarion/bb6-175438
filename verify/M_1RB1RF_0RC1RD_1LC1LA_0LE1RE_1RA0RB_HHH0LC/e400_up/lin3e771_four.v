From L3 Require lin3e565_tail lin3e584_plan lin3e584_row lin3e653_site lin3e653_start lin3e766_view.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e584_row lin3e584_plan lin3e565_tail lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e766_view.
Local Open Scope nat_scope.
Local Opaque lin3e766_roll.retryTest retryRow retryParent.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e566_stream.rowGap lin3e570_slots.feeAt.
From L3 Require Import lin3e584_row lin3e584_plan.
Local Open Scope nat_scope.
Definition extraRuns k T :=
 retryRow (profile k 0) (amount k 0) (fourthAge k) (S (thirdLength (horizonY k))) T.
