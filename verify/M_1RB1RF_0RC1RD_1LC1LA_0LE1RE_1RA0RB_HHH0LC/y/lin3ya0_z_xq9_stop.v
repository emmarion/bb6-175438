(* lin3ya0_z_xq9_stop: lin3xq9_stop, NO LEVEL CAP.  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3i18_cap lin3i47_metfront lin3xs6_z_i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3xs6_z_v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3xs6_z_v08_exit lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_pinchs lin3xs6_z_v14_pinchs lin3v14_twin lin3xs6_z_v14_twin lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v15_turn lin3xs6_z_v15_turn lin3v16_cthree lin3xs6_z_v16_cthree lin3v16_four lin3xs6_z_v16_four lin3v16_modes lin3xs6_z_v16_modes lin3v21_cthree lin3xs6_z_v21_cthree lin3v21_four lin3xs6_z_v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3ya0_z_w48_c_w16_fold lin3w48_c_w20_pinch30 lin3ya0_z_w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3ya0_z_w48_c_w23_pinch1 lin3w48_c_w24_fold lin3ya0_z_w48_c_w24_fold lin3x05_last lin3xs6_z_x05_last lin3x05_merge lin3xs6_z_x05_merge lin3x05_pass lin3xs6_z_x05_pass lin3x05_site lin3y03_num lin3ya0_z_y03_num.
From L3 Require lin3xp0_stop lin3xs6_z_xp0_stop lin3xn0_fold lin3xs6_z_xn0_fold lin3xq9_fold lin3ya0_z_xq9_fold lin3e36_res lin3f01_enter lin3ex4_pass lin3xs6_z_ex4_pass lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3ya0_z_w48_c_w16_fold lin3xp0_site lin3xp0_read lin3xs6_z_xp0_read lin3v21_cthree lin3xs6_z_v21_cthree lin3v15_turn lin3xs6_z_v15_turn lin3e715_saved.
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
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xq9_stop.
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
Theorem fold_strip_stop n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=3 -> lin3xp0_stop.threeWideP k ->
 exists M fr qe h,lin3xs6_z_ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M3 (St & Ed). fold q in St,Ed. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xn0_fold.qeTLF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) 8);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3xn0_fold.qeTLF;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);clear;lia. }
 assert (Rm:lin3xn0_fold.qeTLF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3xs6_z_w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 pose proof (lin3xp0_read.lean_strip n K St Ed) as Lb.
 assert (Rd:lin3xs6_z_ex4_pass.readR n lin3e787_stop.CrossThree (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xn0_fold.qeTLF n)).
 { unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
   exact (lin3ya0_z_xq9_fold.three_reading_fold_strip n rear c M3 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts). }
 pose proof (proj1 Lb) as Rg.
 do 4 eexists. split;[|exact Sz]. split.
 - unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site.
   destruct (lin3xp0_stop.three_site n U c K St Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
 - unfold lin3xs6_z_x05_pass.lastPassO. cbv zeta. intros U c Site.
   destruct (lin3xp0_stop.three_siteO n U c K St Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
