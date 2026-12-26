From L3 Require lin3e221_loop lin3e35_kap lin3e56_memo lin3e584_plan lin3e681_scale lin3e72_ind lin3e761_width lin3e769_width lin3e93_sweep lin3i18_cap lin3v08_fold.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e93_sweep.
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
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Theorem cap_step_two n i : 3<=n -> Nat.even (S n)=true -> lin3v08_fold.capT n i.
Proof.
 intros H He. unfold lin3v08_fold.capT.
 refine (Z.le_trans _ _ _ (lin3e761_width.odd_width (S n) _ He) _).
 rewrite lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(lia)) as S1.
 pose proof (lin3i18_cap.alt_low (lin3e221_loop.level (S n)) i) as A.
 pose proof (lin3i18_cap.limit_low (lin3e221_loop.level (S n)) i false) as L.
 pose proof (lin3e681_scale.scale_large (lin3e221_loop.level (S n)) ltac:(unfold lin3e221_loop.level;lia)) as G.
 replace (lin3e221_loop.level (S n)) with (S n+4) in * by (unfold lin3e221_loop.level;lia).
 revert S1 A L G. generalize (lin3e35_kap.P0K (S n+4)) (lin3e56_memo.lp (lin3e72_ind.seqL (S n)))
   (lin3e584_plan.altitude (S n+4) i) (lin3e769_width.upperLimit (S n+4) i false). intros. lia.
Qed.
