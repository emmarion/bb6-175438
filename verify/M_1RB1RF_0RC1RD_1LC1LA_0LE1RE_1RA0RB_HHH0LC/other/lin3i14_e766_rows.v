From L3 Require lin3e584_plan lin3e584_row lin3e634_seed lin3e653_find lin3e765_back lin3e766_roll lin3i14_e671_return.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e584_row lin3e584_plan lin3e634_seed lin3e653_find lin3i14_e671_return.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque profile amount next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e766_roll lin3e765_back.
Local Open Scope nat_scope.
Local Opaque retryTest.
Local Open Scope nat_scope.
Local Opaque lin3e550_first.firstPrice lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.present lin3e638_launch.phaseStart lin3e653_site.update lin3e636_base.visitDate lin3e570_row.rowIn lin3e636_base.clockState.
Definition shiftTests k z a :=
 let d:=profile k (S z) in let r:=amount k (S z) in
 let m:=indexAge k z in let u:=limitAt d r m in
 match a with
 | 0 => True
 | S b => retryTest d r (3+S z) m u /\
          higherTests retryTest k (S (S z)) b (next_input d r 3) ((u-3-4)/4)
 end.
