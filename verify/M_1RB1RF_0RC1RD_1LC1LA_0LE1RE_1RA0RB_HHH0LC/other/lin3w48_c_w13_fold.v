From L3 Require lin3f27_link lin3i42_link lin3i48_level lin3w12_guards lin3w12_rowg lin3w48_c_w12_level.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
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
Local Open Scope nat_scope.
Definition rowFs U2 U3 U4 us z : list lin3i42_link.gfront :=
 (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2),3)::(lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U3),3)::(lin3w48_c_w12_level.fronts U4 us 0,3)::
 lin3w12_guards.aboveF (fun i=>(lin3w48_c_w12_level.fronts U4 us i,3)) z.
Lemma last_front U2 U3 U4 us z f0 : lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 -> fst (List.last (rowFs U2 U3 U4 us z) f0)=lin3f27_link.F1.
Proof.
 intro Fl. unfold rowFs. rewrite !lin3i48_level.last_cons.
 pose proof (lin3w12_guards.aboveF_last (fun i=>(lin3w48_c_w12_level.fronts U4 us i,3)) z) as La. cbv beta in La.
 refine (eq_trans (f_equal fst La) _). exact Fl.
Qed.
