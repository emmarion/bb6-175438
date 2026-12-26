From L3 Require lin3e565_seed lin3e565_tail lin3e570_slots lin3e572_depth lin3e572_real lin3e653_start lin3e771_four lin3e771_resume.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e570_slots lin3e565_seed lin3e565_tail lin3e572_real lin3e572_depth lin3e653_start.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e766_roll.retryTest lin3e766_view.retryRow lin3e766_view.retryParent.
From L3 Require Import lin3e570_slots lin3e771_four lin3e771_resume.
Local Open Scope nat_scope.
Local Opaque extraRuns afterExtra.
Definition extraThird k T :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 let h:=thirdLength y in let t:=thirdDate h in
 afterExtra d r y (thirdLength (horizonX k)) (feeAt d r t) (extraRuns k T).
