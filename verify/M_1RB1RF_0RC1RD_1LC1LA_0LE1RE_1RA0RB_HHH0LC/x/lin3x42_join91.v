From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3y01h_93 lin3y04_l91 lin3y04_l92.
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
Theorem ninetythree_after (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 86 84 false (lin3v05_end.Wk 87 84) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 89 87 false (lin3v05_end.Wk 90 87) dst.
Proof.
 intros S En. destruct (lin3y04_l91.ninetyone_from_entry src S En) as (a & Ra & Na).
 pose proof (progress_trans _ _ _ _ S Ra) as Sa. destruct (lin3y04_l92.ninetytwo_line a Sa Na) as (b & Rb & Lb).
 destruct (lin3y01h_93.ninetythree_entry a b Sa Rb Lb) as (d & Rd & Nd).
 exists d. exact (conj (progress_trans _ _ _ _ Ra Rd) Nd).
Qed.
