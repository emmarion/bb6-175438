From L3 Require lin3e766_rows lin3e767_back.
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
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e763_chain.windowRows lin3e729_inner.beforeTwo.
From L3 Require Import lin3e766_rows lin3e767_back.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e767_four.thirdStart.
Definition AbovePrices k j := aboveTests k j /\ shiftTests k j (k-7-j).
