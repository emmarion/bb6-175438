(* lin3xs6_z_xp1_stop: lin3xp1_stop WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xp1_stop. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3i18_cap lin3i47_metfront lin3xs6_z_i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3xs6_z_v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3xs6_z_v08_exit lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_pinchs lin3xs6_z_v14_pinchs lin3v14_twin lin3xs6_z_v14_twin lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v15_turn lin3xs6_z_v15_turn lin3v16_cthree lin3xs6_z_v16_cthree lin3v16_four lin3xs6_z_v16_four lin3v16_modes lin3xs6_z_v16_modes lin3v21_cthree lin3xs6_z_v21_cthree lin3v21_four lin3xs6_z_v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3w48_c_w20_pinch30 lin3xs6_z_w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3xs6_z_w48_c_w23_pinch1 lin3w48_c_w24_fold lin3xs6_z_w48_c_w24_fold lin3x05_last lin3xs6_z_x05_last lin3x05_merge lin3xs6_z_x05_merge lin3x05_pass lin3xs6_z_x05_pass lin3x05_site lin3y03_num.
From L3 Require lin3xp1_site lin3xp1_read lin3xs6_z_xp1_read lin3e137_cnt lin3e705_end lin3v05_front lin3i05_law lin3v16_modes lin3xs6_z_v16_modes lin3w48_c_w23_pinch1 lin3xs6_z_w48_c_w23_pinch1 lin3e700_space lin3e36_res lin3f01_enter lin3ex4_pass lin3xs6_z_ex4_pass lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3xm8_site lin3xm8_room lin3xm8_read lin3xs6_z_xm8_read lin3xm8_facts.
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
From L3 Require Import lin3xp1_stop.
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
Theorem one_read n z : let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 -> Nat.even (lin3v16_modes.uOne n)=true -> oneAnyP k ->
 lin3v16_modes.qeOneP n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) (lastTurn k)<=lin3e714_train.limit (upperP k) ->
 lin3xs6_z_ex4_pass.readR n lin3e787_stop.CrossOne (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneP n).
Proof.
 intros k Kz Z1 P64 M2 Pr Stop Lim. assert (K:7<=k) by (clear - Kz;lia).
 destruct (lin3e715_saved.saved_gaps k (lastTurn k) K) as (Len & _). cbv zeta in Len.
 unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k. rewrite <-Len in Lim|-*.
 exact (lin3xs6_z_xp1_read.one_reading_any n rear c M2 K Stop Pr (lin3w48_c_w23_pinch1.one_turns n z Kz) Lim Ts).
Qed.
Theorem one_any_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 -> Nat.even (lin3v16_modes.uOne n)=true -> oneAnyP k ->
 exists M fr qe h,lin3xs6_z_ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M2 Pr Stop. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 unfold oneAnyP in Stop. set (q:=lastTurn k) in *.
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneP n) (18+4*q+0)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 0 (lin3e456_mar.sweep_size (S n)+PK k+3) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 assert (Lim:lin3v16_modes.qeOneP n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3xs6_z_w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 pose proof (one_read n z Kz Z1 P64 M2 Pr Stop ltac:(clear - Lim;fold k q;lia)) as Rd.
 do 4 eexists. split;[|exact Sz]. split.
 - unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site.
   destruct (one_site n U c K Stop Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
 - unfold lin3xs6_z_x05_pass.lastPassO. cbv zeta. intros U c Site.
   destruct (one_siteO n U c K Stop Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
