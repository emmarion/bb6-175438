From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3x42_join91 lin3x43_join lin3y03_l99 lin3y04_l94 lin3y04_l95.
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
Theorem ninetyfive_after (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 86 84 false (lin3v05_end.Wk 87 84) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 91 89 false (lin3v05_end.Wk 92 89) dst.
Proof.
 intros S En. destruct (lin3x42_join91.ninetythree_after src S En) as (a & Ra & Na).
 pose proof (progress_trans _ _ _ _ S Ra) as Sa. destruct (lin3y04_l94.ninetyfour_from_entry a Sa Na) as (b & Rb & Nb).
 destruct (lin3y04_l95.ninetyfive_from_entry b (progress_trans _ _ _ _ Sa Rb) Nb) as (d & Rd & Nd).
 exists d. exact (conj (progress_trans _ _ _ _ Ra (progress_trans _ _ _ _ Rb Rd)) Nd).
Qed.
Theorem ninetyeight_after (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 86 84 false (lin3v05_end.Wk 87 84) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 94 92 false (lin3v05_end.Wk 95 92) dst.
Proof.
 intros S En. destruct (ninetyfive_after src S En) as (a & Ra & Na).
 destruct (lin3x43_join.ninetysix_to_ninetyeight a (progress_trans _ _ _ _ S Ra) Na) as (d & Rd & Nd).
 exists d. exact (conj (progress_trans _ _ _ _ Ra Rd) Nd).
Qed.
Theorem ninetynine_after (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 86 84 false (lin3v05_end.Wk 87 84) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 95 93 false (lin3v05_end.Wk 96 93) dst.
Proof.
 intros S En. destruct (ninetyeight_after src S En) as (a & Ra & Na).
 destruct (lin3y03_l99.ninetynine_from_entry a (progress_trans _ _ _ _ S Ra) Na) as (d & Rd & Nd).
 exists d. exact (conj (progress_trans _ _ _ _ Ra Rd) Nd).
Qed.
