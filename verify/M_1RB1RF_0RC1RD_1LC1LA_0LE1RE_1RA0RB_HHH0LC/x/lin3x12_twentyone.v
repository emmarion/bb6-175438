From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3x10_good lin3x11_rest lin3x11_root lin3x11_twentyone lin3x12_free lin3x12_orbit.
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
Local Notation m21 := lin3x11_root.m21.
Theorem twentyone_from_win : lin3x10_good.mergeWin 17 (4*m21+13) -> forall src dst0:Q*tape,
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x11_twentyone.exitTwo 16 13 dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 17 15 false (lin3v05_end.Wk 18 15) dst.
Proof.
 intros W src dst0 Start Run Ex.
 exact (lin3x11_rest.twentyone_rest _ _ _ _ _ _ _ lin3x12_free.all21 lin3x12_free.fronts21 3 src dst0 lin3x12_orbit.orbit21 W
  lin3x12_free.shape21w lin3x12_free.count21w lin3x12_free.rows_free21 lin3x12_free.last21 lin3x12_free.grow21 Start Run Ex).
Qed.
