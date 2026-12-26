(* lin3ya3_z_xs8_epass: lin3xs8_epass over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e594_prefix lin3e678_scale lin3e696_room lin3e716_seed lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3xs8_series.
From L3 Require lin3e710_exact lin3e705_gate lin3xs6_z_v16_foldg lin3v16_mfour lin3i05_law lin3i16_three lin3xs6_z_i44_pass lin3e716_iter lin3e669_align lin3e573_order lin3e227_upper lin3e395_band lin3e671_law lin3i08_pass lin3x05_site.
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
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e96_ind lin3e91_chain lin3f01_trail lin3xs8_full lin3xs8_band lin3xs8_enter lin3ya3_z_xs8_enter lin3xe9_pass lin3xs6_z_xe9_pass.
From L3 Require Import lin3xs8_epass.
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
Local Open Scope nat_scope.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Theorem full_entered n T (src:Q*tape) : let m:=S n in let k:=level n in let q:=lastTurn k in let g:=externalGap k q in
 k mod 4=2 \/ k mod 4=3 -> 7<=k -> lin3xs8_band.fullFour k q -> 2*(18+4*q)+12<=cntA m false -> 4<=lin3v16_mfour.uWide n -> (L6K k<=g)%N ->
 tailAt n (Lres m (Fb1R m)) (tailPairs q) (tailBase k q) (tailWait q) g T src ->
 exists dst b c,src -[tm]->+ dst /\ 64<=qeLift n /\ lin3xs6_z_i44_pass.enteredM (capOf n) m b (qeLift n) c T dst.
Proof.
 intros m k q g Rt K7 W Count U4 Pay At. assert (K:3<=k) by (clear - K7;lia).
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3xs8_band.chooses_full k q K7 W) as Lift. pose proof (lin3xs8_band.fullcap k q K Lift) as Cap. fold g in Cap.
 unfold qeLift,headOf,capOf. cbv zeta. fold k q. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3i05_law.two_left n M) as (Ev & Two).
   destruct (lin3ya3_z_xs8_enter.full_pinch_pass n q (Fb1R m) g T src Ev Two Room Count Lift U4 Pay Cap At) as (dst & qe & c & Run & Eq & (Q & _) & _ & _ & En).
   exists dst. do 2 eexists. split;[exact Run|]. change (turnsLeft (S n) (tailPairs q)) with (lin3v16_mfour.uWide n) in Eq. fold k in Eq. rewrite <-Eq. split;[exact Q|exact En].
 - destruct (lin3i16_three.three_left n M) as (Ev & One).
   destruct (lin3xs8_series.full_series n q g Room Count Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
   destruct (lin3xs6_z_v16_foldg.fold_entered n _ _ _ g T src Ev One Ser Sm Xa N U4 Pay Cap At) as (dst & qe & c & Run & Sz & (Q & _) & _ & _ & En).
   exists dst. do 2 eexists. split;[exact Run|].
   assert (Eq:qe=PK k+4+lin3v16_mfour.uWide n*(PK k+3)+tailWait q) by (change (lin3v16_mfour.uWide n) with (turnsLeft (S n) (tailPairs q));fold k in Sz;clear - Sz;lia).
   rewrite <-Eq. split;[exact Q|exact En].
Qed.
