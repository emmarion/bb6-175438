From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3v23_low lin3v23_rows lin3y04_l82 lin3y04_l83 lin3y04_l84.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque upperP.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Theorem eightythree_after src : c0 -[tm]->+ src -> lin3i22_rear.nextAt 77 75 false (lin3v05_end.Wk 78 75) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 79 77 false (lin3v05_end.Wk 80 77) dst.
Proof.
 intros S N. destruct (lin3y04_l82.eightytwo_from_entry src S N) as (m & R1 & N1).
 destruct (lin3y04_l83.eightythree_from_entry m (progress_trans _ _ _ _ S R1) N1) as (d & R2 & N2).
 exists d. split;[exact (progress_trans _ _ _ _ R1 R2)|exact N2].
Qed.
Theorem eightyfour_after (src:Q*tape) :
 let k:=level 80 in let q:=lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 77 75 false (lin3v05_end.Wk 78 75) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS 80 77 (20+4*q) (2*P+6) (3*PK k+8) (lin3v19_floor.resOf 80) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS 80 77 (20+4*q) (2*P+6) (3*PK k+8).
Proof.
 intros k q P S N. destruct (eightythree_after src S N) as (m & R1 & N1).
 destruct (lin3y04_l84.eightyfour_from_entry m (progress_trans _ _ _ _ S R1) N1) as (d & R2 & N2 & N3).
 exists d. split;[exact (progress_trans _ _ _ _ R1 R2)|split;[exact N2|exact N3]].
Qed.
