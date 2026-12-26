From L3 Require lin3e756_step lin3e765_rows lin3e767_rows lin3e768_choose.
From Coq Require Import String List Arith Lia NArith ZArith.
From L3 Require Import lin3e756_step.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e765_rows.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e763_chain.windowRows lin3e729_inner.beforeTwo lin3e684_advance.afterSweep lin3e682_law.atCutoff preservedZ lin3e655_edge.lastTail.
From L3 Require Import lin3e767_rows.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e767_four.thirdStart aboveSaved.
From L3 Require Import lin3e768_choose.
Local Open Scope nat_scope.
Local Opaque rear.
Definition savedAfter k j : lin3e756_step.saved := fun R U =>
 let a:=k-7-j in
 exists w,U=rear k (aboveSaved k j a w R) /\ preservedZ k j a w R.
