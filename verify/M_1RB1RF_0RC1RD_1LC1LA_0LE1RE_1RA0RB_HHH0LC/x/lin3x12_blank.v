From BusyCoq Require Individual62 TM.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3w13_nineteen lin3x10_good lin3x11_root lin3x12_twentyone lin3x13_merge lin3y04_l20.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Theorem twentyone_blank_from_win : lin3x10_good.mergeWin 17 (4*lin3x11_root.m21+13) ->
 exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 17 15 false (lin3v05_end.Wk 18 15) dst.
Proof.
 intro W. destruct lin3w13_nineteen.nineteen_closed as (src & Start & Nx).
 destruct (lin3y04_l20.twenty_from_entry src Start Nx) as (mid & Go & Out & Hand).
 destruct (lin3x12_twentyone.twentyone_from_win W src mid Start Go (conj Out Hand)) as (dst & Run & Nx2).
 exists dst. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx2].
Qed.
Theorem twentyone_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 17 15 false (lin3v05_end.Wk 18 15) dst.
Proof. exact (twentyone_blank_from_win lin3x13_merge.merge_win21). Qed.
