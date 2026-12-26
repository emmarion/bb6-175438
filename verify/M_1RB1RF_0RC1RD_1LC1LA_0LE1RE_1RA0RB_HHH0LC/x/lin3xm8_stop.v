From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From L3 Require lin3e36_res lin3f01_enter lin3ex4_pass lin3w48_c_w16_fold lin3xm8_site lin3xm8_room lin3xm8_read lin3xm8_facts.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation lastPassO := lin3x05_pass.lastPassO.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation uT := lin3v08_fold.uT.
Local Notation FV := lin3f27_link.FV.
Local Open Scope nat_scope.
Import lin3x05_site.
(* lin3xm8_stop: THE STOP LAW for the pinch's CrossTwo up to R = 60/13 (X = 2^pK, y = measured k q, R = X/(1021 y)), any trail head; no lower limit at 15/4.
   Front FE and size qeCrossP, the same as the old stop's. *)
Definition twoLeanP (k:nat) : Prop := let q:=lastTurn k in
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo /\ (13*2^pK k<=60*1021*lin3e699_pin.measured k q)%Z.
(* pair site to trail, for the plain site and the occupied one *)
Lemma two_site n U c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xm8_site.twoRoom n q ->
 lin3e787_site.siteAt n U c -> exists dst,c -[tm]->* dst /\ tailSite n q (lin3e787_visit.lastRear k U) lin3e787_stop.CrossTwo dst.
Proof.
 intros k q K Stop Rm (_ & _ & Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xm8_site.tail_two_room n q _ c (lin3e700_space.room_to_cross n K) Test Rm Site).
Qed.
Lemma two_siteO n U c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xm8_site.twoRoom n q ->
 occSite n U c -> exists dst,c -[tm]->* dst /\ tailSite n q (occRear k U) lin3e787_stop.CrossTwo dst.
Proof.
 intros k q K Stop Rm (_ & Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xm8_site.tail_two_room n q _ c (lin3e700_space.room_to_cross n K) Test Rm Site).
Qed.
Theorem two_read n z : let k:=level n in k=z+7 -> (64<=pK k)%Z -> k mod 4=2 -> twoLeanP k ->
 lin3ex4_pass.readR n lin3e787_stop.CrossTwo (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v14_cross.qeCrossP n).
Proof.
 intros k Kz P64 M2 (Stop & Ed). subst k. assert (K:7<=level n) by (clear - Kz;lia).
 pose proof (lin3xm8_room.lean_roomTwo n K Stop Ed) as Lr. pose proof (lin3xm8_room.twoRoom_lean n K Lr) as Rm. unfold lin3xm8_room.leanRoomTwo in Lr. cbv zeta in Lr.
 destruct (lin3xm8_facts.two_facts n z Kz Stop) as (Room & Cnt & Gt & En & U4 & Lq).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 assert (Jc:length (previousGaps (level n) (lastTurn (level n)))<=lin3e707_train.ceiling (level n)).
 { rewrite Len. pose proof (lin3w11_size.wide_half (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (lastTurn (level n))) as W. pose proof (lin3f16_older.last_small (level n)) as Ls.
   pose proof (Nat.Div0.mul_div_le (lastTurn (level n)) 2) as Q. unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   revert W Ls Q. generalize (wideMarker (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (lastTurn (level n))) (lastTurn (level n)/2) (P0K (level n)) (lastTurn (level n)). clear. intros j h p q W Ls Q. nia. }
 unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts.
 destruct (lin3xm8_read.two_reading_any n (lastTurn (level n)) rear c M2 Room Cnt Stop Rm Lr Gt En U4 Tgs Jc
   ltac:(intro Hn;rewrite Hn in Len;cbn [length] in Len;clear - Len Lq;lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz. exists mid. split;[exact Run|].
 unfold lin3v14_cross.qeCrossP. cbv zeta. rewrite <-Len.
 match goal with |- context[lin3h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.
Theorem two_lean_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 -> twoLeanP k ->
 exists M fr qe h,lin3ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M2 Tw. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (two_read n z Kz P64 M2 Tw) as Rd. destruct Tw as (Stop & Ed). set (q:=lastTurn k) in *.
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
 pose proof (lin3xm8_room.twoRoom_lean n K (lin3xm8_room.lean_roomTwo n K Stop Ed)) as Rm.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v14_cross.qeCrossP n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (lin3e456_mar.sweep_size (S n)+2*PK k+6) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v14_cross.qeCrossP;cbv zeta;rewrite ?Nat.add_1_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 do 4 eexists. split;[|exact Sz]. split.
 - unfold lin3v15_faceg.lastPass. cbv zeta. intros U c Site.
   destruct (two_site n U c K Stop Rm Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
 - unfold lin3x05_pass.lastPassO. cbv zeta. intros U c Site.
   destruct (two_siteO n U c K Stop Rm Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
