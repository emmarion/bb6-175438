From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3perf_early.
From L3 Require lin3e221_loop lin3e257_measured lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3r_rules lin3v05_end lin3w48_c_y01h_level lin3x03_ltwo lin3x32_frame lin3x34_cap lin3x63_probe lin3xd0_level.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e257_measured.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
Local Notation gfront := lin3i42_link.gfront.
Local Notation qeTwo := lin3x03_ltwo.qeTwo.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation twoTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n))))).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3x34_cap.anyLifts ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
From L3 Require Import lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Theorem table117 : lin3xd0_level.shortLineF 113 lin3x63_probe.r117=true.
Proof. rewrite <-lin3perf_early.e_shortLineF_ok. vm_cast_no_check (eq_refl true). Qed.
Theorem onehundredseventeen_from_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 112 109 dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 113 111 false (lin3v05_end.Wk 114 111) dst.
Proof.
 intros Start Run En.
 exact (lin3xd0_level.short_level 113 lin3x63_probe.r117 src dst0 (eq_trans (eq_sym (lin3xd0_level.short_eq 113 lin3x63_probe.r117)) table117) Start Run En).
Qed.
Definition next117 : LineLevel := let r:=lin3x63_probe.r117 in Build_LineLevel (lR r) (lS r) (lM r+1)%Z (lT r) (lQ r) (lU r) (lCut r).
Theorem refused_next : lin3xd0_level.shortLineF 113 next117=false.
Proof. rewrite <-lin3perf_early.e_shortLineF_ok. vm_cast_no_check (eq_refl false). Qed.
