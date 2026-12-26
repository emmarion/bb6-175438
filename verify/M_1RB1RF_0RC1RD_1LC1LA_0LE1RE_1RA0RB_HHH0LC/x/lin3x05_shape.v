From L3 Require lin3e221_loop lin3e257_measured lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e774_residue lin3e786_switch lin3v06_coarse lin3v06_grow lin3x05_case lin3x05_cross lin3x05_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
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
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Lemma root_big n z : level n=z+7 -> 2*(8*level n+64)<=rootDate (level n).
Proof.
 intro K. destruct (lin3v06_coarse.coarse_root n z K) as [_ R2]. cbv zeta in R2.
 pose proof (lin3v06_grow.pow_lin z) as P. lia.
Qed.
Theorem occ_root_low n z :
 let k:=level n in k=z+7 -> rootDate k mod 4=3 -> lin3x05_case.lowBand k -> lin3e786_switch.secondToll k=true ->
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) (lastTurn k) -> lin3x05_cross.occRoot k.
Proof.
 intros k K M B T L. destruct (lin3x05_case.case_three_low k ltac:(lia) M B T) as [Cs X].
 split;[exact Cs|]. split;[exact X|]. split;[exact (root_big n z K)|exact (conj L T)].
Qed.
Theorem occ_root_middle n z :
 let k:=level n in k=z+7 -> rootDate k mod 4=3 -> lin3e774_residue.middle (dP (lowD k 3)) (lin3x05_guard.contact k) ->
 lin3e786_switch.secondToll k=true ->
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) (lastTurn k) -> lin3x05_cross.occRoot k.
Proof.
 intros k K M B T L. destruct (lin3x05_case.case_three_middle k ltac:(lia) M B T) as [Cs X].
 split;[exact Cs|]. split;[exact X|]. split;[exact (root_big n z K)|exact (conj L T)].
Qed.
