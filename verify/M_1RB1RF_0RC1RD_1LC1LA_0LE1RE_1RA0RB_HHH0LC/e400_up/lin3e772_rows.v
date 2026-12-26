From L3 Require lin3e767_paid lin3e767_rows lin3e768_choose lin3e769_test lin3e771_rows lin3e771_third.
From Coq Require Import String List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e763_chain.windowRows lin3e729_inner.beforeTwo.
From L3 Require Import lin3e767_rows.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e767_four.thirdStart aboveSaved.
From L3 Require Import lin3e767_paid lin3e768_choose.
Local Open Scope nat_scope.
Local Opaque rear.
From L3 Require Import lin3e769_test lin3e771_third.
Local Open Scope nat_scope.
Local Transparent aboveSaved.
Local Opaque extraThird lin3e766_base.fourthRuns bandCheck.
From L3 Require Import lin3e771_rows.
Local Open Scope nat_scope.
Local Opaque paidThird.
Definition mergeRows k j w R :=
 if bandCheck k then rear k (aboveSaved k j (k-7-j) w R)
 else if needsCarry k then extraThird k (tailOf k j w R)
 else paidThird k (aboveSaved k j (k-7-j) w R).
