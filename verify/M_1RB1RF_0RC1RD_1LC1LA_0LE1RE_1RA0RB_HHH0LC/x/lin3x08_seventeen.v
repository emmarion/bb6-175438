From L3 Require lin3e137_cnt lin3e221_loop lin3e35_kap lin3e395_band lin3e83_law lin3f27_link lin3h05_origin lin3h18_room lin3h92_meter lin3i31_cert lin3v20_lfour lin3v20_mid lin3v20_room lin3w08_flag lin3w08_occ lin3w08_root lin3w09_orbit17 lin3w09_root lin3w09_rows17 lin3x03_mid lin3x07_site lin3x07_step lin3x08_plug lin3x08_ready.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt lin3w09_rows17 lin3w09_orbit17.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation r17 := lin3w08_root.m17.
Local Notation cap17 := (fun FbN=>lin3e395_band.initial_width 14 FbN).
Local Notation CR17 := (lin3x03_mid.cutDate lin3w08_root.m17 2).
Local Notation v17 := (lin3x03_mid.cutRow 13 lin3w08_root.m17 2).
Theorem occupied17 : lin3x08_plug.occupiedAt 13 r17.
Proof.
 split;[|split;[exact lin3w08_occ.over17|split;[|exact lin3w08_root.late17]]].
 - intros Q H. apply lin3w08_root.limit17. revert H. generalize r17. clear. intros. lia.
 - split;[exact (lin3x08_plug.odd_one r17)|]. left. exact (proj1 (proj2 (proj2 lin3w08_occ.class17))).
Qed.
Lemma room17R : forall Q, Q<4*r17+13 -> lin3h05_origin.roomAtO true 13 Q.
Proof.
 intros Q H. pose proof (lin3v20_room.line_room 13 eq_refl ltac:(clear;unfold level;lia)) as (R1 & _). change (level 13) with 17 in R1.
 pose proof lin3w08_root.late17 as E. pose proof lin3w08_root.m17_val as V.
 apply lin3h18_room.exact_roomO;[clear;unfold level;lia| |].
 - change (lin3e83_law.pK (level 13)) with (Z.of_nat (lin3e35_kap.P0K 17)). rewrite lin3i31_cert.p0_seventeen.
   change (Z.of_nat (level 13)) with 17%Z. clear R1 E. revert H V. generalize r17. clear. intros. lia.
 - revert R1 E H. generalize r17 (lin3h92_meter.lastTurnL 17) (lin3e137_cnt.kL 14). clear. intros. lia.
Qed.
Theorem root17 : lin3w09_root.rootPart 13 r17 CR17 v17.
Proof.
 apply (lin3x08_plug.root_occupied 13 r17).
 - clear. unfold level. lia.
 - pose proof lin3w08_root.m17_val as V. revert V. generalize r17. clear. unfold level. intros. lia.
 - exact occupied17.
 - exact room17R.
Qed.
Theorem ready17 : lin3x08_ready.rootReady 13 CR17.
Proof. exact (lin3x08_plug.occupied_ready 13 r17 ltac:(clear;unfold level;lia) occupied17). Qed.
Theorem stop17 : lin3x07_site.lineStopV 13 CR17 v17 cap17 (S (lin3h92_meter.lastTurnL (level 13))) lin3f27_link.F1 (lin3v20_lfour.qeFour 13).
Proof. exact (lin3x08_plug.stop_fourR 13 CR17 v17 eq_refl ltac:(clear;unfold level;lia) ready17 lin3w08_flag.four_band17). Qed.
Definition guards17 : Prop :=
 lin3x07_step.lineRowsV 13 CR17 v17 (S (lin3h92_meter.lastTurnL (level 13))) 10 lin3f27_link.F1 (lin3v20_lfour.qeFour 13) (lin3v20_mid.midRows lt17 qs17 ws17).
