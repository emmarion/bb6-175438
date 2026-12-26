From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3x29_join lin3x30_blank59 lin3x31_sixtyfive_run lin3y04_l62 lin3y04_l63.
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
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Theorem sixtyfive_after60 (src:Q*tape) : c0 -[tm]->+ src -> nextAt 55 53 false (Wk 56 53) src ->
 exists dst,src -[tm]->+ dst /\ nextAt 61 59 false (Wk 62 59) dst.
Proof.
 intros S0 N0.
 destruct (lin3x29_join.sixtyone_after src S0 N0) as (s1 & R1 & N1). pose proof (progress_trans _ _ _ _ S0 R1) as S1.
 destruct (lin3y04_l62.sixtytwo_from_entry s1 S1 N1) as (s2 & R2 & N2). pose proof (progress_trans _ _ _ _ S1 R2) as S2.
 destruct (lin3y04_l63.sixtythree_from_entry s2 S2 N2) as (s3 & R3 & N3). pose proof (progress_trans _ _ _ _ S2 R3) as S3.
 destruct (lin3x31_sixtyfive_run.sixtyfive_after s3 S3 N3) as (dst & R4 & N4).
 exists dst. split;[|exact N4].
 exact (progress_trans _ _ _ _ R1 (progress_trans _ _ _ _ R2 (progress_trans _ _ _ _ R3 R4))).
Qed.
Theorem sixtyfive_closed : exists dst,c0 -[tm]->+ dst /\ nextAt 61 59 false (Wk 62 59) dst.
Proof.
 destruct lin3x30_blank59.fiftynine_closed as (src & S0 & N0).
 destruct (sixtyfive_after60 src S0 N0) as (dst & Run & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ S0 Run)|exact Nx].
Qed.
