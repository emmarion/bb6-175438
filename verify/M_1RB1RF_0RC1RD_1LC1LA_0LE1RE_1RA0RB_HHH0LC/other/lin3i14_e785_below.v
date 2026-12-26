From L3 Require lin3e756_step lin3e785_rows lin3e785_third lin3i14_e785_rows.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e584_plan.amount lin3e584_row.profile lin3e41_tow.dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Local Open Scope nat_scope.
Local Opaque lin3e767_back.aboveRuns lin3e636_base.clockState lin3e20_zone.runsZ.
From Coq Require Import String.
From L3 Require Import lin3e756_step.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e729_inner.beforeTwo lin3e687_row.dbAt lin3e686_select.startDepth.
From L3 Require Import lin3e785_rows lin3i14_e785_rows lin3e785_third.
Local Open Scope nat_scope.
Local Opaque fromThird earlySaved prepaidRuns prepaidTests.
Definition belowInfo k z : lin3e756_step.saved := fun R U =>
 let a:=k-7-z in
 exists w,U=fromThird k z (prepaidRuns k z a w R) /\ earlySaved k z a w R.
