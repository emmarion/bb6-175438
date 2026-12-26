From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e395_band lin3i22_rear lin3i31_cert lin3r_rules lin3v05_end lin3v20_mid lin3w08_root lin3w09_join lin3w09_orbit17 lin3w09_root lin3w09_rows17 lin3x07_site lin3x07_step lin3z01_blank_run.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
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
From L3 Require Import lin3r_rules.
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
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3w09_join.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation lineRowsV := lin3x07_step.lineRowsV.
From L3 Require Import lin3w09_rows17 lin3w09_orbit17.
Unset Lia Cache.
Unset Nia Cache.
Local Notation cap17 := (fun FbN=>lin3e395_band.initial_width 14 FbN).
Theorem seventeen_from CR v0 mm fr qe :
 rows17 -> ties17 ->
 lin3w09_root.rootPart 13 lin3w08_root.m17 CR v0 ->
 lin3x07_site.lineStopV 13 CR v0 cap17 mm fr qe ->
 lineRowsV 13 CR v0 mm 10 fr qe (lin3v20_mid.midRows lt17 qs17 ws17) ->
 exists dst,c0 -[tm]->+ dst /\ nextAt 13 11 false (Wk 14 11) dst.
Proof.
 intros N TI RP Pass LR.
 destruct lin3z01_blank_run.blank_sixteen_child as (dst0 & Run & Out & Band & HF & HW).
 rewrite <-m17_same in RP.
 exact (line_step_blankV 13 CR v0 10 25 _ _ mm fr qe _ dst0 eq_refl ltac:(clear;lia) ltac:(clear;lia) eq_refl ltac:(clear;unfold level;lia)
   (or_introl (le_n 17)) ltac:(clear;lia) lin3i31_cert.seventeen_cert lin3i31_cert.lifts_seventeen Band HF HW
   (lin3w09_root.line_midR 13 _ CR v0 25 _ _ _ _ _ _ _ ltac:(clear;unfold level;lia) ltac:(clear;lia) lin3i31_cert.seventeen_cert lin3i31_cert.lifts_seventeen
     (seventeen_orbit N TI) RP) Pass LR Run Out).
Qed.
