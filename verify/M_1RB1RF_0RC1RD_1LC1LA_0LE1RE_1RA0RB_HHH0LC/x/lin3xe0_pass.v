From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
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
From L3 Require lin3ex4_pass lin3i09_gate lin3xe0_site lin3xe0_read lin3v05_front lin3v06_coarse lin3w11_size.
Local Open Scope nat_scope.
(* lin3xe0_pass: THE STOP PASS OF A LATE CrossTwo STOP (k = 3 mod 4), both rears; twin of the Two branch of lin3ex4_pass.stop_pass. *)
Lemma late_turns n z : let m:=S n in let k:=level n in let q:=lastTurn k in k=z+7 -> 4<=lin3e705_end.turnsLeft m (S (18+4*q)).
Proof.
 intros m k q Kz.
 assert (N:n=z+3) by (unfold k,level in Kz;lia).
 destruct (lin3v05_front.cnt_closed m) as [C1 _].
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
 pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
 replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
 assert (Em:m=z+4) by (unfold m;lia).
 destruct (lin3w11_size.turns_near m q (S (18+4*q))) as (_ & T2).
 - revert C1 D4 FZ Em. generalize (4^(5+z)) (lin3e137_cnt.cntA m false). clear. intros. lia.
 - clear. lia.
 - revert C1 D4 FZ Em T2. generalize (4^(5+z)) (lin3e137_cnt.cntA m false) (lin3e705_end.turnsLeft m (S (18+4*q))). clear. intros. lia.
Qed.
Lemma late_stop k q : (7<=k) -> lin3xe0_site.lateBand k (S q) -> lastTurn k=S q /\ lin3e787_stop.chooseStop k (S q)=lin3e787_stop.CrossTwo.
Proof.
 intros K (A & B). pose proof (lin3w02_s16gen.measured_pos k (S q)) as P.
 assert (St:lin3e787_stop.chooseStop k (S q)=lin3e787_stop.CrossTwo).
 { unfold lin3e787_stop.chooseStop. cbv zeta. rewrite (proj2 (Z.leb_gt _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
 split;[|exact St]. apply (lin3w02_s16gen.stop_turn k q K);rewrite St;discriminate.
Qed.
Theorem late_pass n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=3 -> (64<=pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xe0_site.lateBand k q ->
 lin3v14_cross.qeCrossF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k) ->
 lin3ex4_pass.both n (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v14_cross.qeCrossF n).
Proof.
 intros k q Kz K4 P64 Stop Band Lim. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (late_turns n z Kz) as U4. cbv zeta in U4. fold k q in U4.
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
 split.
 - unfold lin3v15_faceg.lastPass. cbv zeta. intros U c (_ & _ & Test & Site). fold k q in Test,Site|-*. rewrite Stop in Test,Site.
   destruct (lin3xe0_site.tail_two_late n q _ c K Room Test Band Site) as (c1 & R0 & Ts).
   destruct (Rd _ c1 Ts) as (mid & Run & At). exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
 - unfold lin3x05_pass.lastPassO. cbv zeta. intros U c (_ & Test & Site). fold k q in Test,Site|-*. rewrite Stop in Test,Site.
   destruct (lin3xe0_site.tail_two_late n q _ c K Room Test Band Site) as (c1 & R0 & Ts).
   destruct (Rd _ c1 Ts) as (mid & Run & At). exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem late_stop_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> k mod 4=3 -> (64<=pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xe0_site.lateBand k q ->
 exists M fr qe h,lin3ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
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
