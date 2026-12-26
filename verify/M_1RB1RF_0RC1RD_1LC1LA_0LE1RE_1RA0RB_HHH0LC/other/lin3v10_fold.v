From L3 Require lin3b2_rle lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e653_start lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e716_iter lin3e720_land lin3e729_slots lin3e786_switch lin3e787_visit lin3f27_fold lin3i08_join lin3i08_ten lin3i48_shape.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard lin3e671_law lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e716_iter.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Lemma marker_half C : mk2 C<=C/2+1.
Proof.
 unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
 pose proof (Nat.div_mod_eq (C+1) 2). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia.
Qed.
Theorem rear_rows2 k (U:list run) ws (T:list run) :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 lin3e695_law.rootFirst k C ->
 lin3e786_switch.secondToll k=true -> lin3e653_start.horizonX k<=lin3e668_law.finalCall C ->
 U=lin3f27_fold.rowsRuns ws T ->
 lin3e787_visit.lastRear k U=
 lin3e716_iter.rearAfter d r C (mk2 C) (S (lastTurn k-C))
  (lin3e729_slots.slotRuns (dP d) (lin3e720_land.slots k C) (lin3f27_fold.rowsRuns (lin3i48_shape.secondRow k::ws) T)).
Proof.
 intros C d r F Toll L EU.
 rewrite (lin3i08_join.first_rear k U F). fold C d r.
 rewrite (lin3i08_ten.bottom_rows k ws T U Toll L EU). reflexivity.
Qed.
