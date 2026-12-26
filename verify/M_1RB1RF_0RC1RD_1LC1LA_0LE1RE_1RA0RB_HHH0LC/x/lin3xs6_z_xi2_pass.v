(* lin3xs6_z_xi2_pass: lin3xi2_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xi2_pass. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xi2_step lin3xs6_z_xi2_step lin3xi2_site lin3xi2_rear lin3ex4_pass lin3xs6_z_ex4_pass lin3xg0_pass lin3xs6_z_xg0_pass lin3w59_read lin3xs6_z_w59_read lin3w59_word lin3xs6_z_w59_word lin3w60_step lin3xs6_z_w60_step lin3y04_switch lin3xg0_reg lin3xs6_z_xg0_reg lin3xg0_rest lin3xs6_z_xg0_rest lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3i18_cap lin3i47_metfront lin3xs6_z_i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3xs6_z_v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3xs6_z_v08_exit lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_pinchs lin3xs6_z_v14_pinchs lin3v14_twin lin3xs6_z_v14_twin lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v15_turn lin3xs6_z_v15_turn lin3v16_cthree lin3xs6_z_v16_cthree lin3v16_four lin3xs6_z_v16_four lin3v16_modes lin3xs6_z_v16_modes lin3v21_cthree lin3xs6_z_v21_cthree lin3v21_four lin3xs6_z_v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3w48_c_w20_pinch30 lin3xs6_z_w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3xs6_z_w48_c_w23_pinch1 lin3w48_c_w24_fold lin3xs6_z_w48_c_w24_fold lin3x05_last lin3xs6_z_x05_last lin3x05_merge lin3xs6_z_x05_merge lin3x05_pass lin3xs6_z_x05_pass lin3x05_site lin3y03_num.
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
From L3 Require Import lin3xi2_pass.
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
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Local Notation lastPassB := lin3xs6_z_xi2_step.lastPassB.
Theorem read_B n mode M fr qe : let k:=level n in let q:=lastTurn k in
 7<=k -> lin3e787_stop.chooseStop k q=mode -> lin3v09_site.roomGuard n q mode -> lin3xs6_z_ex4_pass.readR n mode M fr qe -> lastPassB n M fr qe.
Proof.
 intros k q K Stop Rg Rd. unfold lin3xs6_z_xi2_step.lastPassB. cbv zeta. intros B c Site.
 pose proof (site_roomB n B c K) as ST. cbv zeta in ST. fold k q in ST. rewrite Stop in ST.
 destruct (ST Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem stop_passB n0 z s : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> (64<=pK k)%Z -> stopRB k s=true -> lin3y03_num.stopP k s ->
 exists M fr qe h,lastPassB n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 P64 R SP. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 pose proof (lin3w48_c_w24_fold.turns_four3 n z Kz) as U4.
 pose proof (lin3w48_c_w23_pinch1.one_turns n z Kz) as U1.
 assert (Room:forall M fr qe h,lin3ex4_pass.sizeP n z M fr qe h -> qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { intros M fr qe h (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3xs6_z_w48_c_w16_fold.occ_sizes n z qe h Kz Hh W1 W2)))). }
 assert (Rg:forall mode,lin3e787_stop.chooseStop k q=mode -> lin3f01_guard.tailArith k q mode -> lin3v09_site.roomGuard n q mode).
 { intros mode St Ar. apply lin3v09_site.guard_room. pose proof (lin3f01_guard.last_guard n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite St in Tg. exact (Tg Ar). }
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 unfold stopRB in R. destruct (Nat.eqb (k mod 4) 2) eqn:M2;[apply Nat.eqb_eq in M2|destruct (Nat.eqb (k mod 4) 3) eqn:M3;[apply Nat.eqb_eq in M3|discriminate R]].
 - pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
   destruct s;try discriminate R;cbn [lin3y03_num.stopP] in SP;cbv zeta in SP;fold q in SP.
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:lin3ex4_pass.sizeP n z (mP n) (lin3v16_modes.frOneP n) (lin3v16_modes.qeOneP n) (18+4*q+0)).
     { apply (lin3ex4_pass.size_of n z _ _ _ 0 (lin3e456_mar.sweep_size (S n)+PK k+3) 7);[clear;lia|unfold lin3v16_modes.frOneP;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_B n lin3e787_stop.CrossOne _ _ _ K St (Rg _ St Ar)). unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3xs6_z_v16_modes.one_reading_pinch n rear c M2 K St Ar U1 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:lin3ex4_pass.sizeP n z (mP n) (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n) (18+4*q+2)).
     { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|unfold lin3v14_twin.frMP;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_B n lin3e787_stop.CrossThree _ _ _ K St (Rg _ St Ar)). unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3xs6_z_v16_cthree.three_reading_pinch n rear c M2 K St Ar U2 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & E1 & E2). fold q in St,E1,E2.
     assert (Sz:lin3ex4_pass.sizeP n z (mP n) lin3f27_link.F1 (lin3v21_cthree.qeTL n) (18+4*q+2)).
     { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) 8);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v21_cthree.qeTL;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     pose proof (lin3w26_lean.lean_three n K St E1 E2) as Lb.
     apply (read_B n lin3e787_stop.CrossThree _ _ _ K St (proj1 Lb)). unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3xs6_z_v21_cthree.three_reading_pinch_lean n rear c M2 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:lin3ex4_pass.sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3)).
     { apply (lin3ex4_pass.size_of n z _ _ _ 3 (lin3e456_mar.sweep_size (S n)+4*PK k+11) 9);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_B n lin3e787_stop.CrossFour _ _ _ K St (Rg _ St Ar)). unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3xs6_z_v16_four.four_reading_pinch n rear c M2 K St Ar U4 ltac:(clear - Rm;fold k q;lia) Ts).
 - pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
   destruct s;try discriminate R;cbn [lin3y03_num.stopP] in SP;cbv zeta in SP;fold q in SP.
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:lin3ex4_pass.sizeP n z (mF n) (lin3v16_modes.frOneF n) (lin3v16_modes.qeOneF n) (18+4*q+0)).
     { apply (lin3ex4_pass.size_of n z _ _ _ 0 (PK k+4) 7);[clear;lia|unfold lin3v16_modes.frOneF;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v16_modes.qeOneF,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_B n lin3e787_stop.CrossOne _ _ _ K St (Rg _ St Ar)). unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3xs6_z_v16_modes.one_reading_fold n rear c M3 K St Ar U1 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:lin3ex4_pass.sizeP n z (mF n) (lin3v08_fold.frT n true) (lin3v08_fold.qeT n true) (18+4*q+2)).
     { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|unfold lin3v08_fold.frT;destruct (_ && _)%bool;discriminate| | | | | |exact Cap];
       unfold lin3v08_fold.qeT;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_B n lin3e787_stop.CrossThree _ _ _ K St (Rg _ St Ar)). unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3xs6_z_v16_cthree.three_reading_fold n rear c M3 K St Ar U2 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:lin3ex4_pass.sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3)).
     { apply (lin3ex4_pass.size_of n z _ _ _ 3 (4*PK k+12) 9);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_B n lin3e787_stop.CrossFour _ _ _ K St (Rg _ St Ar)). unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3xs6_z_v16_four.four_reading_fold n rear c M3 K St Ar U4 ltac:(clear - Rm;fold k q;lia) Ts).
   + destruct SP as (St & Ed). fold q in St,Ed.
     assert (Sz:lin3ex4_pass.sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3)).
     { apply (lin3ex4_pass.size_of n z _ _ _ 3 (4*PK k+12) 9);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     pose proof (lin3w24_room.lean_room n K St Ed) as Lr.
     apply (read_B n lin3e787_stop.CrossFour _ _ _ K St (lin3v21_four.room_of_lean n K Lr)). unfold lin3xs6_z_ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3xs6_z_v21_four.four_reading_fold_lean n rear c M3 K St Lr U4 ltac:(clear - Rm;fold k q;lia) Ts).
Qed.
