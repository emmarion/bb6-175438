From BusyCoq Require Individual62 TM.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3w08_bundle lin3w10_rows lin3w10_seventeen lin3x08_seventeen_run.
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
From L3 Require Import lin3w10_seventeen.
Local Open Scope nat_scope.
Theorem seventeen_closed_from : lin3w10_rows.rootGuard17 ->
 exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 13 11 false (lin3v05_end.Wk 14 11) dst.
Proof.
 intro R. exact (lin3x08_seventeen_run.seventeen_from_rows lin3w08_bundle.rows17_closed lin3w08_bundle.ties17_closed (lin3w10_rows.guards17_from R)).
Qed.
Theorem seventeen_closed : exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 13 11 false (lin3v05_end.Wk 14 11) dst.
Proof. exact (seventeen_closed_from root_guard_closed). Qed.
