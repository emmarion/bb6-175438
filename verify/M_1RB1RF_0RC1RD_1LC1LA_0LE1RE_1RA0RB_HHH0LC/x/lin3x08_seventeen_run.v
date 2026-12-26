From BusyCoq Require Individual62 TM.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3w08_root lin3w09_join_run lin3w09_orbit17 lin3w09_rows17 lin3x03_mid lin3x08_seventeen.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
From L3 Require Import lin3w09_rows17 lin3w09_orbit17 lin3x08_seventeen.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation CR17 := (lin3x03_mid.cutDate lin3w08_root.m17 2).
Local Notation v17 := (lin3x03_mid.cutRow 13 lin3w08_root.m17 2).
Theorem seventeen_from_rows : rows17 -> ties17 -> guards17 ->
 exists dst,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 13 11 false (lin3v05_end.Wk 14 11) dst.
Proof. intros N TI LR. exact (lin3w09_join_run.seventeen_from CR17 v17 _ _ _ N TI root17 stop17 LR). Qed.
