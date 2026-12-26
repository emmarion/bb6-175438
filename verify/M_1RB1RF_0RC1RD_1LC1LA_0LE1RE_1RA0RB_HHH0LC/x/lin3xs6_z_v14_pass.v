(* lin3xs6_z_v14_pass: lin3v14_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v14_pass. *)
From L3 Require lin3e221_loop lin3e671_law lin3e699_guard lin3e716_iter lin3e91_chain lin3i08_pass lin3xs6_z_i08_pass lin3i47_metsite lin3xs6_z_i47_metsite lin3i47_put lin3i48_level lin3i48_shape lin3v14_face lin3xs6_z_v14_face.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e671_law.
From L3 Require Import lin3e91_chain lin3e699_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law.
From L3 Require Import lin3e91_chain.
From L3 Require Import lin3e91_chain lin3e716_iter.
From L3 Require Import lin3v14_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation stopPass := lin3xs6_z_v14_face.stopPass.
Theorem stop_pass_mergeFour n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k mod 4=2 -> 7<=k -> lin3i48_level.closedW n z ->
 stopPass n z (lin3i08_pass.startMeter m (Fb1R m)) (lin3i48_level.frOf n) (lin3i48_level.qeOf n) (S (S q)) (C/2).
Proof.
 intros m k q C K4 K (H & Count & (In & Test & M & Fit & Force & Digit) & (U4 & J0 & Jc) & (First & Mk & Cq & Toll & Hx & _)).
 unfold lin3xs6_z_v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3i48_shape.rear_rows k U _ _ First Mk Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (lin3xs6_z_i47_metsite.met_site_front n U c K4 K H Count Site In Test M Fit Force Digit U4 J0 Jc) as (mid & Run & At).
 exists mid. split;[exact Run|]. unfold lin3xs6_z_v14_face.passed. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B =>
   destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold lin3i48_level.qeOf,lin3i48_level.frOf. cbv zeta. unfold lin3i48_shape.rowsOf.
 subst m. subst k. subst q C.
 rewrite Es,<-Ew,<-Rear. exact At.
Qed.
