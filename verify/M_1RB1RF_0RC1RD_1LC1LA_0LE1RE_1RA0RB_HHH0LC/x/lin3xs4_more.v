From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e707_token lin3e710_exact lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_pair lin3e787_site lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3e9_unit lin3ex4_pass lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_join lin3i08_pass lin3i08_root lin3i09_gate lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w01_gen lin3w23_marker lin3w24_room lin3w26_lean lin3w41_band lin3w41_tail lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3w59_read lin3w59_word lin3w60_step lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3x92_cap lin3xd9_pass lin3xe0_pass lin3xe0_read lin3xe0_site lin3xe9_pass lin3xf1_pass lin3xf5_pass lin3xg0_pass lin3xi9_pass lin3xm8_room lin3xm8_site lin3xm8_stop lin3xn0_fold lin3xp0_read lin3xp0_site lin3xp0_stop lin3xp1_site lin3xp1_stop lin3xq9_fold lin3xs4_stop lin3y03_num.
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
Local Open Scope nat_scope.
From L3 Require Import lin3xd9_band lin3xd9_tail lin3xd9_site lin3xd9_read lin3e787_visit lin3e368_origin lin3e787_site lin3e705_gate.
Local Open Scope nat_scope.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation twoPass := lin3xs4_stop.twoPass.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation selected := lin3e787_site.selected.
Local Notation uT := lin3v08_fold.uT.
Local Notation stopP := lin3y03_num.stopP.
Local Notation ThreeLean := lin3y03_num.ThreeLean.
(* lin3xs4_more (gen_more.py, stage lin3xs4): the stop passes proved after lin3ex4_pass (Merged, Late, TwoLean, OneAny, ThreeWide, the fold strip, ThreeLean on the fold, the switch child, Short, the lifted stop with its marker there or gone),
   each for ANY rear, in the form StopOK. *)
Theorem ok_one n z M fr qe h : onePass n M fr qe -> sizeP n z M fr qe h -> StopOK n z (S (lastTurn (level n))).
Proof. intros P Sz. exists M,fr,qe,h. split;[left;split;[reflexivity|exact P]|exact Sz]. Qed.
Ltac fin L := let M:=fresh in let f:=fresh in let q:=fresh in let h:=fresh in let P:=fresh in let Sz:=fresh in destruct L as (M & f & q & h & P & Sz);exact (ok_one _ _ M f q h P Sz).
Theorem ok_old n0 z s : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> lin3ex4_pass.stopR k s=true -> stopP k s -> StopOK n z (S (lastTurn k)).
Proof. intros n k Kz Z1 P64 R SP. fin (lin3xs4_stop.stop_one n0 z s Kz Z1 P64 R SP). Qed.
Theorem merged_pass n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=3 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> mergeBand k q ->
 lin3v14_cross.qeCrossF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k) ->
 onePass n (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xd9_pass.qeMerged n).
Proof.
 intros k q Kz K4 Stop Band Lim. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3xd9_pass.merged_turns n z Kz) as U7. cbv zeta in U7. fold k q in U7.
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 assert (Es:mergedSize k (lin3e705_end.turnsLeft (S n) (S (18+4*q))) (S (3+2*(q+2)))=lin3xd9_pass.qeMerged n).
 { unfold mergedSize,lin3xd9_pass.qeMerged,lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra. cbv zeta. fold k q. clear. lia. }
 assert (Rd:forall R (c1:Q*tape),mergedSite n q R c1 -> exists mid,c1 -[tm]->+ mid /\
   lin3i03_meter.metAt (lin3e395_band.initial_width (S n) (Fb1R (S n))) (S n) (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (lin3xd9_pass.qeMerged n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den R) mid).
 { intros R c1 Ts.
   destruct (lin3xd9_pass.merged_reading n q R c1 K4 K Room Cnt U7 Ts) as (c2 & R1 & At). fold k in At. rewrite Es in At.
   assert (Q64:64<=lin3xd9_pass.qeMerged n).
   { rewrite <-Es. unfold mergedSize. pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as Big. unfold PK. clear - Big. lia. }
   destruct (lin3v08_fold.k1_gaps n (lin3xd9_pass.qeMerged n) R c2 K Q64) as (dst & R2 & At2).
   - fold k q. unfold lin3xd9_pass.qeMerged. fold k q. clear - Lim. destruct (Nat.even _);lia.
   - exact At.
   - exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 R2)|exact At2]. }
 unfold lin3xs4_stop.onePass. cbv zeta. intros rear c (Test & Site). fold k q in Test,Site|-*. rewrite Stop in Test,Site.
   destruct (tail_two_merged n q _ c K Room Test Band Site) as (c1 & R0 & Ts).
   destruct (Rd _ c1 Ts) as (mid & Run & At). exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.

Theorem merged_stop_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> k mod 4=3 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> mergeBand k q ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M3 Stop Band. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xd9_pass.qeMerged n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (2*PK k+7+(if Nat.even (lin3e705_end.turnsLeft (S n) (S (18+4*q))) then 1 else 0)) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3xd9_pass.qeMerged,lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra;cbv zeta;rewrite ?Nat.add_1_r;fold k q;clear;destruct (Nat.even _);lia. }
 do 4 eexists. split;[|exact Sz]. apply (merged_pass n z Kz M3 Stop Band).
 destruct Sz as (_ & Hh & (W1 & W2) & _).
 pose proof (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))) as L. cbv zeta in L. fold k q in L.
 unfold lin3xd9_pass.qeMerged in L. fold k q in L. clear - L. subst k q n. cbv zeta in L. destruct (Nat.even _);lia.
Qed.

Theorem late_pass n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=3 -> (64<=lin3e83_law.pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xe0_site.lateBand k q ->
 lin3v14_cross.qeCrossF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k) ->
 onePass n (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v14_cross.qeCrossF n).
Proof.
 intros k q Kz K4 P64 Stop Band Lim. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3xe0_pass.late_turns n z Kz) as U4. cbv zeta in U4. fold k q in U4.
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 pose proof (lin3i09_gate.gates_last k K) as Gt. pose proof (lin3i09_gate.enables_two k K Stop) as En.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & Tgs). cbv zeta in Len.
 assert (Rd:forall rear (c1:Q*tape),lin3xe0_site.lateSite n q rear c1 -> exists mid,c1 -[tm]->+ mid /\
   lin3i03_meter.metAt (lin3e395_band.initial_width (S n) (Fb1R (S n))) (S n) (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE (lin3v14_cross.qeCrossF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) mid).
 { intros rear c1 Ts. unfold lin3v14_cross.qeCrossF in Lim|-*. cbv zeta in Lim|-*. fold k q in Lim|-*.
   pose proof (lin3xe0_read.late_site_reading n q rear c1) as Lr. cbv zeta in Lr. fold k in Lr.
   destruct (Lr K4 K Room Cnt Gt En Band U4 Tgs) as (mid & qq & Run & Sz & At);[|intro E;rewrite E in Len;cbn [length] in Len;clear - Len Lq;lia|exact Ts|].
   { rewrite Len. clear - Lim. lia. }
   rewrite Len in Sz.
   exists mid. split;[exact Run|].
   match goal with |- context[lin3h97_link.frontS _ _ _ ?a] => replace a with qq by (clear - Sz;lia) end. exact At. }
 unfold lin3xs4_stop.onePass. cbv zeta. intros rear c (Test & Site). fold k q in Test,Site|-*. rewrite Stop in Test,Site.
   destruct (lin3xe0_site.tail_two_late n q _ c K Room Test Band Site) as (c1 & R0 & Ts).
   destruct (Rd _ c1 Ts) as (mid & Run & At). exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.

Theorem late_stop_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> k mod 4=3 -> (64<=lin3e83_law.pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xe0_site.lateBand k q ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M3 P64 Stop Band. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v14_cross.qeCrossF n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (2*PK k+7) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra;cbv zeta;rewrite ?Nat.add_1_r;fold k q;clear;lia. }
 do 4 eexists. split;[|exact Sz]. apply (late_pass n z Kz M3 P64 Stop Band).
 destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))).
Qed.

Lemma two_siteO n rear c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xm8_site.twoRoom n q ->
 siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossTwo dst.
Proof.
 intros k q K Stop Rm (Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xm8_site.tail_two_room n q _ c (lin3e700_space.room_to_cross n K) Test Rm Site).
Qed.

Theorem two_lean_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> lin3xm8_stop.twoLeanP k ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M2 Tw. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3xm8_stop.two_read n z Kz P64 M2 Tw) as Rd. destruct Tw as (Stop & Ed). set (q:=lastTurn k) in *.
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
 pose proof (lin3xm8_room.twoRoom_lean n K (lin3xm8_room.lean_roomTwo n K Stop Ed)) as Rm.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v14_cross.qeCrossP n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (lin3e456_mar.sweep_size (S n)+2*PK k+6) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v14_cross.qeCrossP;cbv zeta;rewrite ?Nat.add_1_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 do 4 eexists. split;[|exact Sz]. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
   destruct (two_siteO n rear c K Stop Rm Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.

Lemma one_siteO n rear c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne ->
 siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossOne dst.
Proof.
 intros k q K Stop (Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xp1_site.tail_one_any n q _ c (lin3e700_space.room_to_cross n K) Test Site).
Qed.

Theorem one_any_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> Nat.even (lin3v16_modes.uOne n)=true -> lin3xp1_stop.oneAnyP k ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M2 Pr Stop. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 unfold lin3xp1_stop.oneAnyP in Stop. set (q:=lastTurn k) in *.
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneP n) (18+4*q+0)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 0 (lin3e456_mar.sweep_size (S n)+PK k+3) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 assert (Lim:lin3v16_modes.qeOneP n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 pose proof (lin3xp1_stop.one_read n z Kz Z1 P64 M2 Pr Stop ltac:(clear - Lim;fold k q;lia)) as Rd.
 do 4 eexists. split;[|exact Sz]. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
   destruct (one_siteO n rear c K Stop Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.

Lemma three_siteO n rear c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3xp0_site.threeRoom n q ->
 siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossThree dst.
Proof.
 intros k q K Stop Rm (Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xp0_site.tail_three_strip n q _ c (lin3e700_space.room_to_cross n K) Test Rm Site).
Qed.

Theorem strip_stop n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=2 -> lin3xp0_stop.threeWideP k ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M2 (St & Ed). fold q in St,Ed. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v21_cthree.qeTL n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) 8);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v21_cthree.qeTL;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 assert (Rm:lin3v21_cthree.qeTL n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 pose proof (lin3xp0_read.lean_strip n K St Ed) as Lb.
 assert (Rd:lin3ex4_pass.readR n lin3e787_stop.CrossThree (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v21_cthree.qeTL n)).
 { unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
   exact (lin3xp0_read.three_reading_strip n rear c M2 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts). }
 pose proof (proj1 Lb) as Rg.
 do 4 eexists. split;[|exact Sz]. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
   destruct (three_siteO n rear c K St Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.

Theorem fold_strip_stop n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=3 -> lin3xp0_stop.threeWideP k ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M3 (St & Ed). fold q in St,Ed. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xn0_fold.qeTLF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) 8);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3xn0_fold.qeTLF;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);clear;lia. }
 assert (Rm:lin3xn0_fold.qeTLF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 pose proof (lin3xp0_read.lean_strip n K St Ed) as Lb.
 assert (Rd:lin3ex4_pass.readR n lin3e787_stop.CrossThree (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xn0_fold.qeTLF n)).
 { unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
   exact (lin3xq9_fold.three_reading_fold_strip n rear c M3 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts). }
 pose proof (proj1 Lb) as Rg.
 do 4 eexists. split;[|exact Sz]. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
   destruct (three_siteO n rear c K St Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.

Theorem lean_stop_pass n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=3 -> stopP k ThreeLean ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 M3 SP. set (q:=lastTurn k). assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2. pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 cbn [stopP] in SP. cbv zeta in SP. destruct SP as (St & E1 & E2). fold q in St,E1,E2.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xn0_fold.qeTLF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) 8);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3xn0_fold.qeTLF;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (lin3v08_fold.uT n);clear;lia. }
 assert (Rm:lin3xn0_fold.qeTLF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 do 4 eexists. split;[|exact Sz].
 pose proof (lin3w26_lean.lean_three n K St E1 E2) as Lb.
 apply (lin3xs4_stop.read_one n lin3e787_stop.CrossThree _ _ _ K St (proj1 Lb)). unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
 exact (lin3xn0_fold.three_reading_fold_lean n rear c M3 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts).
Qed.

Theorem switch_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> chooseStop k q=MergeFour -> lin3w59_read.switchBand k q -> lin3w59_word.collideAt n q ->
 Nat.even (turnsLeft (S n) (lin3e705_gate.tailPairs q))=false ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 P64 K4 Stop Band Coll Ue. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3w60_step.switch_room n z Kz) as Rm. cbv zeta in Rm. fold k q in Rm.
 pose proof (lin3w60_step.uS_four n z Kz) as U4. unfold lin3w60_step.uS in U4. fold k q in U4.
 exists (lin3i08_pass.startMeter (S n) (Fb1R (S n))),lin3f27_link.FE,(lin3w59_read.qeSw n),(20+4*q).
 split.
 - unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site. fold k q. pose proof Site as (Test & Sel). fold k q in Test,Sel. rewrite Stop in Test,Sel. cbn [selected] in Sel.
   exact (lin3xg0_pass.switch_rear n _ c K4 K Stop Band U4 Ue Lq Rm Coll Test Sel).
 - pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw. pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3w60_step.uS in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. change (turnsLeft (S n) (20+4*q)) with (turnsLeft (S n) (20+4*lastTurn (level n))).
   replace (turnsLeft (S n) (20+4*lastTurn (level n))) with (lin3v08_fold.uT n) by (unfold lin3v08_fold.uT;f_equal;lia).
   assert (Eq:lin3w59_read.qeSw n=lin3e456_mar.sweep_size (S n)+5*PK k+15+turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)+(3+2*(q+2))) by reflexivity.
   rewrite Eq,Eu,Nat.mul_add_distr_r. generalize dependent (turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)). generalize dependent (lin3e456_mar.sweep_size (S n)). clearbody q.
   split;[discriminate|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. exact (lin3ex4_pass.cap_pinch n0 z K4 N4).
Qed.

Theorem short_rear n M fr qe : let k:=level n in let q:=lastTurn k in lin3e787_stop.chooseStop k q=lin3e787_stop.MergeTwo ->
 (forall rear (c:Q*tape),lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) lin3e787_stop.MergeTwo -> lin3e787_pair.pairSite n q rear lin3e787_stop.MergeTwo c ->
  exists dst,c -[tm]->+ dst /\ lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) dst) ->
 onePass n M fr qe.
Proof.
 intros k q Stop Rd. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site. fold k q. pose proof Site as (Test & Sel). fold k q in Test,Sel. rewrite Stop in Test,Sel. cbn [selected] in Sel. exact (Rd _ c Test Sel).
Qed.
Theorem pinch_short_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> k mod 4=2 -> lin3xi9_pass.shortTwo k q ->
 onePass n (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) /\
 lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2).
Proof.
 intros n k q Kz Z1 K4 B. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw. pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_pinch n0 z K4 N4)];
   unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 split;[|exact Sz]. apply (short_rear n _ _ _ (lin3xi9_pass.short_two_stop k q B)). intros rear c Test Sel.
 exact (lin3xi9_pass.pinch_short_rear n rear c K4 K B U2 (lin3xi9_pass.size_room n z _ _ _ _ Kz Sz) Test Sel).
Qed.

Theorem fold_short_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> k mod 4=3 -> lin3xi9_pass.shortTwo k q ->
 onePass n (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xi9_pass.qeSF n) /\
 lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xi9_pass.qeSF n) (18+4*q+2).
Proof.
 intros n k q Kz Z1 K4 B. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xi9_pass.qeSF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_fold n0 z K4 N4)];
   unfold lin3xi9_pass.qeSF,lin3v08_exit.shortSize;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
 split;[|exact Sz]. apply (short_rear n _ _ _ (lin3xi9_pass.short_two_stop k q B)). intros rear c Test Sel.
 exact (lin3xi9_pass.fold_short_rear n rear c K4 K B U2 (lin3xi9_pass.size_room n z _ _ _ _ Kz Sz) Test Sel).
Qed.

Section Lift.
From L3 Require Import lin3e41_tow lin3e570_row lin3e594_prefix lin3e663_drift lin3e664_solid lin3e664_prefix lin3e672_lean lin3e675_zero lin3e716_rear lin3e716_turn lin3e525_plan lin3e669_origin lin3e695_base lin3e787_pair lin3e37_lean lin3e137_cnt lin3e96_ind lin3f01_trail lin3e710_exact lin3e705_gate lin3w41_band lin3w41_tail.
Local Open Scope nat_scope.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.
Theorem lift_siteR n rear c :
 let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 7<=k -> liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 siteR n rear c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 exists dst,c -[tm]->+ dst /\ (L6K k<=externalGap k q)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q)
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) h rear)) dst.
Proof.
 intros k q d r h K H Count (_ & Sel) In Test M Fit Force Digit.
 fold k q in Sel. rewrite (lift_stop k q H) in Sel.
 change (pairSite n q rear MergeFour c) in Sel.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 fold d r in V,Rap. fold d in L.
  assert (Old:kept d r (S q) h rear [(passGaps d r (S q) h,None,None)] rear).
 { split;[exact In|]. reflexivity. }
 destruct (turn_kept d r (S q) h rear _ rear V Rap L Test Old M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 change (walks (dP d) (rowIn d r (S q)) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 assert (E0:den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) pre Y).
 { unfold denZ. change (upperP k) with (dP d). rewrite <-Eq. reflexivity. }
 destruct (site_lift_tail n q rear c pre post Y T1 Room (chooses_lift k q K H) Count Sel E0 Act)
   as (dst & Run & Pay & End).
 exists dst. split;[exact Run|]. split;[exact Pay|].
 assert (Out':runsZ (upperP (level n)) post T1=
   trailRuns (previousGaps (level n) (S (lastTurn (level n)))) (putRear d r (S q) h rear)) by exact Out.
 cbv zeta in End. rewrite Out' in End. exact End.
Qed.

Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Hypothesis W : lin3w41_band.liftFour k q.
Hypothesis Cq : C<q.
(* marker 0 of the root row still there at the date S q: the visit count is S (S q) *)
Theorem ok_lift : 0<wideMarker d r (S q) -> StopOK n z (S (S q)).
Proof.
 intro J0. assert (K:7<=k) by (clear - Kz;lia). pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 destruct (lin3xe9_pass.last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 exists (lin3xe9_pass.capOf n),(lin3xf1_pass.frLift n),(lin3xe9_pass.qeLift n),(18+4*q+4). split;[|exact (lin3xf1_pass.size_lift n0 z Kz Z1 Rt)].
 right. split;[reflexivity|]. split;[exact J0|]. unfold lin3xs4_stop.twoPass. cbv zeta. intros rear c Site.
 destruct (lift_siteR n rear c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At).
 destruct (lin3xf1_pass.read_lift n0 z Kz Z1 Rt W J0 _ m1 Pay At) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
(* marker 0 gone there: the visit count is S q *)
Theorem ok_gone : 2*(8*k+64)<=C -> (lin3e9_unit.AP (upperP k)<lin3e573_order.valueAt d r (S q) 0)%Z -> StopOK n z (S q).
Proof.
 intros Big Ap. assert (K:7<=k) by (clear - Kz;lia). pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 assert (J0:wideMarker d r (S q)=0) by (apply lin3x92_cap.marker_gone;rewrite (lin3i08_join.root_scale k);exact Ap).
 destruct (lin3xe9_pass.last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & _). cbv zeta in Len. rewrite J0 in Len.
 assert (Em:previousGaps k (S q)=[]) by (destruct (previousGaps k (S q));[reflexivity|cbn in Len;clear - Len;lia]).
 refine (ok_one n z (lin3xe9_pass.capOf n) lin3f27_link.FE (lin3xe9_pass.qeZero n) (18+4*q) _ (lin3xe9_pass.size_zero n0 z Kz Z1 Rt)).
 unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (lift_siteR n rear c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At). rewrite Em in At.
 destruct (lin3xf5_pass.read_gone n0 z Kz Z1 P64 Rt W Ap Cq Big _ _ m1 Pay J0 At eq_refl) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
End Lift.
