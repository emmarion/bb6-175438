From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e769_rows.
From Coq Require Import String List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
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
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e763_chain.windowRows lin3e729_inner.beforeTwo lin3e765_rows.preservedZ lin3e655_edge.lastTail.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Open Scope nat_scope.
Local Opaque lin3e767_four.thirdStart lin3e767_rows.aboveSaved.
Local Open Scope nat_scope.
Local Opaque lin3e768_choose.rear.
From L3 Require Import lin3e769_rows.
Local Open Scope nat_scope.
Definition history n j src D := let k:=level n in
 j+7<=k /\ exists c,src -[L3]->+ c /\ tenAfter n j (k-7-j) c D.
