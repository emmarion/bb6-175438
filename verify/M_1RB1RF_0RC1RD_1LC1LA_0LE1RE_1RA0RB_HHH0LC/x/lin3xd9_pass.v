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
From L3 Require lin3ex4_pass lin3i09_gate lin3v05_front lin3v06_coarse lin3w11_size lin3h96_series lin3i03_lead lin3i16_three lin3e137_cnt.
From L3 Require Import lin3xd9_band lin3xd9_tail lin3xd9_site lin3xd9_read.
Local Open Scope nat_scope.
(* lin3xd9_pass: THE STOP PASS OF A FULL-MERGE CrossTwo STOP (k = 3 mod 4), both rears.  Exit front F1 (not FE), size qeCrossF + [u even]. *)
Definition qeMerged n : nat := let k:=level n in let q:=lastTurn k in
 lin3v14_cross.qeCrossF n+(if Nat.even (lin3e705_end.turnsLeft (S n) (S (18+4*q))) then 1 else 0).
Theorem merged_reading n q rear src :
 let m:=S n in let k:=level n in let h:=S (18+4*q) in let u:=lin3e705_end.turnsLeft m h in
 k mod 4=3 -> 7<=k -> partialSpace n q -> 2*(18+4*q)+12<=lin3e137_cnt.cntA m false -> 7<=u ->
 mergedSite n q rear src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3e714_reserve.margin 9 (p4 (upperP k)) lin3e93_sweep.K1 0 (mergedSize k u (S (3+2*(q+2)))) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k h u K4 K7 Room Room2 U7 (w & Pr & At & Ser).
 fold k h in Pr,At,Ser.
 destruct (lin3i16_three.three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (lin3f01_site.turn_facts n q Room) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 1 I0) as (_ & _ & X & _).
 replace (18+4*q+1) with h in X by (unfold h;lia).
 assert (N0:2*h+4<=lin3e137_cnt.cntA m false) by (unfold h;lia).
 destruct (met_final_merged n (Fb1R m) h _ _ _ src Ev One X N0 At) as (c2 & R2 & F).
 destruct (met_front_merged n (Fb1R m) _ c2 Ev One F) as (mid & R3 & Fr).
 clear At F.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold m k in Cs.
 destruct (lin3e705_end.turns_spec m h N0) as (_ & T0). fold u in T0.
 assert (Ub:u<=P0K k) by lia. assert (Tb:S (3+2*(q+2))<=P0K k) by lia.
 match type of Fr with lin3i03_lead.frontM _ _ _ ?RR _ =>
 assert (St:forall s0,lin3i03_lead.frontP m (Fb1R m) s0 -> exists ob len e,lin3i03_meter.StepM s0 ob len e /\
   lin3e714_reserve.margin 9 (p4 (upperP k)) lin3e93_sweep.K1 0 (mergedSize k u (S (3+2*(q+2)))) 3 e /\ den RR 0inf=ob (den (trailRuns (previousGaps k q) rear) 0inf)) end.
 { intros s0 F0. exact (merged_trail n (Fb1R m) (S (3+2*(q+2))) u _ _ _ w _ K7 Ev One Ser (conj U7 Ub) Tb Pr s0 F0). }
 destruct (lin3i03_meter.met_step _ m _ _ _ _ mid St Fr) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
Lemma merged_turns n z : let m:=S n in let k:=level n in let q:=lastTurn k in k=z+7 -> 7<=lin3e705_end.turnsLeft m (S (18+4*q)).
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
Lemma merged_stop k q : (7<=k) -> mergeBand k (S q) -> lastTurn k=S q /\ lin3e787_stop.chooseStop k (S q)=lin3e787_stop.CrossTwo.
Proof.
 intros K (A & B). pose proof (lin3w02_s16gen.measured_pos k (S q)) as P.
 assert (St:lin3e787_stop.chooseStop k (S q)=lin3e787_stop.CrossTwo).
 { unfold lin3e787_stop.chooseStop. cbv zeta. rewrite (proj2 (Z.leb_gt _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
 split;[|exact St]. apply (lin3w02_s16gen.stop_turn k q K);rewrite St;discriminate.
Qed.
Theorem merged_pass n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=3 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> mergeBand k q ->
 lin3v14_cross.qeCrossF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k) ->
 lin3ex4_pass.both n (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (qeMerged n).
Proof.
 intros k q Kz K4 Stop Band Lim. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (merged_turns n z Kz) as U7. cbv zeta in U7. fold k q in U7.
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 assert (Es:mergedSize k (lin3e705_end.turnsLeft (S n) (S (18+4*q))) (S (3+2*(q+2)))=qeMerged n).
 { unfold mergedSize,qeMerged,lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra. cbv zeta. fold k q. clear. lia. }
 assert (Rd:forall R (c1:Q*tape),mergedSite n q R c1 -> exists mid,c1 -[tm]->+ mid /\
   lin3i03_meter.metAt (lin3e395_band.initial_width (S n) (Fb1R (S n))) (S n) (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (qeMerged n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den R) mid).
 { intros R c1 Ts.
   destruct (merged_reading n q R c1 K4 K Room Cnt U7 Ts) as (c2 & R1 & At). fold k in At. rewrite Es in At.
   assert (Q64:64<=qeMerged n).
   { rewrite <-Es. unfold mergedSize. pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as Big. unfold PK. clear - Big. lia. }
   destruct (lin3v08_fold.k1_gaps n (qeMerged n) R c2 K Q64) as (dst & R2 & At2).
   - fold k q. unfold qeMerged. fold k q. clear - Lim. destruct (Nat.even _);lia.
   - exact At.
   - exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 R2)|exact At2]. }
 split.
 - unfold lin3v15_faceg.lastPass. cbv zeta. intros U c (_ & _ & Test & Site). fold k q in Test,Site|-*. rewrite Stop in Test,Site.
   destruct (tail_two_merged n q _ c K Room Test Band Site) as (c1 & R0 & Ts).
   destruct (Rd _ c1 Ts) as (mid & Run & At). exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
 - unfold lin3x05_pass.lastPassO. cbv zeta. intros U c (_ & Test & Site). fold k q in Test,Site|-*. rewrite Stop in Test,Site.
   destruct (tail_two_merged n q _ c K Room Test Band Site) as (c1 & R0 & Ts).
   destruct (Rd _ c1 Ts) as (mid & Run & At). exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem merged_stop_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> k mod 4=3 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> mergeBand k q ->
 exists M fr qe h,lin3ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M3 Stop Band. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (qeMerged n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (2*PK k+7+(if Nat.even (lin3e705_end.turnsLeft (S n) (S (18+4*q))) then 1 else 0)) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold qeMerged,lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra;cbv zeta;rewrite ?Nat.add_1_r;fold k q;clear;destruct (Nat.even _);lia. }
 do 4 eexists. split;[|exact Sz]. apply (merged_pass n z Kz M3 Stop Band).
 destruct Sz as (_ & Hh & (W1 & W2) & _).
 pose proof (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))) as L. cbv zeta in L. fold k q in L.
 unfold qeMerged in L. fold k q in L. clear - L. subst k q n. cbv zeta in L. destruct (Nat.even _);lia.
Qed.
