From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3x43_ninetyseven lin3y04_l96 lin3y04_l98.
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
Theorem ninetyseven_after (src:Q*tape) :
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 91 89 false (lin3v05_end.Wk 92 89) src -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 93 91 false (lin3v05_end.Wk 94 91) dst.
Proof.
 intros Start Nx. destruct (lin3y04_l96.ninetysix_line src Start Nx) as (d & Run & En).
 exact (lin3x43_ninetyseven.ninetyseven_from_entry src d Start Run En).
Qed.
Theorem ninetysix_to_ninetyeight (src:Q*tape) :
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 91 89 false (lin3v05_end.Wk 92 89) src -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 94 92 false (lin3v05_end.Wk 95 92) dst.
Proof.
 intros Start Nx. destruct (ninetyseven_after src Start Nx) as (d & Run & Nx2).
 destruct (lin3y04_l98.ninetyeight_from_entry d (progress_trans _ _ _ _ Start Run) Nx2) as (dst & Run2 & Nx3).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Run2)|exact Nx3].
Qed.
