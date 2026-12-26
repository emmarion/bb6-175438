From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e655_edge lin3e682_law lin3e729_inner lin3e756_step lin3e764_map lin3e765_rows lin3e767_rows lin3e768_choose lin3e769_rows lin3e772_rows lin3e775_choice lin3e775_paid lin3e776_pair.
From Coq Require Import String List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop lin3e655_edge lin3e682_law lin3e764_map lin3e729_inner lin3e756_step.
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
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e763_chain.windowRows beforeTwo cutoffZ lin3e684_advance.afterSweep atCutoff preservedZ lastTail.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e767_rows.
Local Open Scope nat_scope.
Local Opaque lin3e767_four.thirdStart aboveSaved.
From L3 Require Import lin3e768_choose.
Local Open Scope nat_scope.
Local Opaque rear.
From L3 Require Import lin3e769_rows.
Local Open Scope nat_scope.
Local Transparent aboveSaved.
Local Opaque lin3e771_third.extraThird lin3e766_base.fourthRuns lin3e769_test.bandCheck.
From L3 Require Import lin3e772_rows.
Local Open Scope nat_scope.
Local Opaque mergeRows.
From L3 Require Import lin3e775_choice lin3e775_paid lin3e776_pair.
Local Open Scope nat_scope.
Local Opaque takeShort shortThird.
Definition shortRows k j w R :=
 if takeShort k then (if needsCarry k then doubleThird k (aboveSaved k j (k-7-j) w R)
                      else shortThird k (aboveSaved k j (k-7-j) w R))
 else mergeRows k j w R.
Definition shortInfo k j (D:lin3e756_step.saved) : lin3e756_step.saved := fun R U =>
 let a:=k-7-j in exists w,U=shortRows k j w R /\ preservedZ k j a w R /\
 D R (rear k (aboveSaved k j a w R)).
Definition shortReturn n j src (D:lin3e756_step.saved) :=
 let k:=level n in
 exists c R U site mid,src -[L3]->+ c /\ tenAfter n j (k-7-j) c D /\
 c -[L3]->+ site /\ atCutoff n (cutoffZ k j) site /\ lastTail k (k-7) R /\
 shortInfo k j D R U /\ c -[L3]->* mid /\ beforeTwo n U mid.
