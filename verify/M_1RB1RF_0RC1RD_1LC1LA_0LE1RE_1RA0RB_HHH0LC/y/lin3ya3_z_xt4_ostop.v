(* lin3ya3_z_xt4_ostop: lin3xt4_ostop over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e716_iter lin3e716_seed lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_trail.
From L3 Require lin3ya3_z_xt4_oread lin3w23_marker lin3e504_hist lin3e671_law lin3e712_rest lin3e714_train lin3e715_saved lin3e787_stop lin3e83_law lin3f01_site lin3f27_link lin3i08_pass lin3v08_fold lin3xs6_z_v15_faceg lin3v16_modes lin3w23_marker lin3w48_c_w23_pinch1 lin3xs6_z_x05_pass lin3x05_site.
From L3 Require lin3v16_modes lin3w48_c_w23_pinch1 lin3f01_enter lin3xs6_z_ex4_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Import lin3x05_site.
From L3 Require Import lin3xt4_ostop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.
Local Notation lastPass := lin3xs6_z_v15_faceg.lastPass.
Local Notation lastPassO := lin3xs6_z_x05_pass.lastPassO.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation uT := lin3v08_fold.uT.
Local Notation FV := lin3f27_link.FV.
Local Open Scope nat_scope.
Theorem one_read_odd n z : let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> Nat.even (lin3v16_modes.uOne n)=false -> oneOddP k ->
 lin3v16_modes.qeOneP n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) (lastTurn k)<=lin3e714_train.limit (upperP k) ->
 lin3xs6_z_ex4_pass.readR n lin3e787_stop.CrossOne (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneP n).
Proof.
 intros k Kz Z1 P64 M2 Pr (Stop & Edge) Lim. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lm.
 destruct (lin3e715_saved.saved_gaps k (lastTurn k) K) as (Len & _). cbv zeta in Len.
 unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k. rewrite <-Len in Lim,Lm|-*.
 assert (Ne:lin3e712_rest.previousGaps k (lastTurn k)<>[]) by (intro E;rewrite E in Lm;cbn in Lm;lia).
 exact (lin3ya3_z_xt4_oread.one_reading_odd n rear c M2 K Stop Edge Pr (lin3w48_c_w23_pinch1.one_turns n z Kz) Lim Ne Ts).
Qed.
