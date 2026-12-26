From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e227_relay lin3e705_end lin3e709_walk lin3e712_rest lin3f11_child lin3h94_tail lin3x04_pass.
From L3 Require lin3xu9_two lin3ya8_z_xu9_two lin3b2_rle lin3e223_place lin3e257_measured lin3e368_origin lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e700_space lin3e729_caller lin3e756_wide lin3e785_join lin3e787_stop lin3e787_visit lin3e83_law lin3e9_unit lin3f01_enter lin3f01_site lin3f02_site lin3f18_sweep lin3f27_link lin3i22_rear lin3v05_end lin3v19_floor lin3xs6_z_v23_chain lin3v23_low lin3w23_marker lin3w37_stop lin3xs6_z_w37_stop lin3w48_c_w14_facts lin3x04_stop lin3x05_child lin3x05_guard lin3x05_site lin3y03_kid.
From L3 Require lin3x05_child lin3x05_site lin3x05_guard lin3x04_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3ex4_kid lin3xs6_z_ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3w23_marker lin3ex4_ostop lin3xs6_z_ex4_ostop.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route lin3xt6_three lin3ya3_z_xt6_three lin3ya8_z_xt6_three.
From L3 Require lin3ya8_z_xu9_route lin3xu9_reg lin3ya8_z_xu4_kstop lin3ya8_z_xu4_kstopo lin3xs6_z_x48_gstop lin3w37_stop lin3xs6_z_w37_stop lin3ex4_ostop lin3xs6_z_ex4_ostop lin3xs4_stop lin3h05_origin.
From L3 Require Import lin3xu9_kid.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3xs6_z_v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Local Notation CrossThree := lin3e787_stop.CrossThree.
From L3 Require lin3ya5_num lin3ya5_lift lin3ya5_site lin3ya5_route lin3ya5_reg lin3ya5_kstop lin3w60_step lin3e705_gate lin3h94_tail lin3e93_sweep lin3xs4_kid lin3ya8_z_xs4_kid lin3ya8_z_xs9_kid lin3ya8_z_xu1_kid lin3f02_last lin3f15_child lin3e105_skel lin3e51_wakef lin3w37_stop lin3f01_site lin3f01_enter.
Local Notation uS := lin3w60_step.uS.
Local Notation quadDrop := lin3ya5_num.quadDrop.
Local Notation kidSide n := (lin3e709_walk.lastSide false (uS n)).
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
From L3 Require lin3ya4_rear0 lin3ya4_rear4 lin3e108_l1s lin3ya9_lkid lin3ya5_kid lin3e134_fast lin3e137_cnt lin3e368_origin lin3e36_res lin3yb2_route lin3yb2_reg lin3xw6_chain lin3xv3_num lin3h94_tail lin3h94_fold lin3h96_series lin3e92_inv lin3xe0_trail.
(* lin3yb2_kid: LATE AND NESTED LATE CROSSTWO ON THE CHILD ROUTE (k = 0 mod 4), any depth, below 60/13: lin3yb2_route.late_land at route_kid, the site lin3yb2_route.two_pair, the three ends of lin3ya5_kstop.
   kid_parts : ANY trail relation with an exit (trailExitS) and a site law gives the three parts of StopM (free, occupied, First): the stop is an argument.
   Size stated as stop Two: head 19+4q, 2*PK+4.  Exit KV (XV).  StopM says nothing at a missing root: read it with a root.  No test, no level cap. *)
Local Notation T0 k := (lin3e83_law.tokJ k (20+8*(lastTurn k+2)+2) (S (3+2*(lastTurn k+2))+2)).
Local Notation nestW := lin3xw6_chain.nestW.
Local Notation siteLaw n TD := (forall rear c,lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->+ dst /\ exists h a t g R,TD rear h a t g R /\ (lin3e37_lean.L6K (level n)<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG (level n) g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst).
Theorem kid_parts n (TD:lin3x48_gstop.tdT) st : let k:=level n in let q:=lastTurn k in 7<=k -> (64<=pK k)%Z -> cbOf st (PK k)<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) (hhOf st q) ->
 lin3ya5_kstop.trailExitS n TD (hhOf st q) (cbOf st (PK k)) -> siteLaw n TD -> lin3ya8_z_xu1_kid.StopM n (hhOf st q) (cbOf st (PK k)).
Proof.
 intros k q K Pk Cb U Ex Law. pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (lin3xs4_kid.sizes_of n st K) as Sz. fold k q in Sz.
 split;[|split].
 - intros RC Sg. split;[exact Sz|]. exists (fun U0=>TD (lin3e787_visit.lastRear k U0)). split.
   + unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (Law _ c (lin3xs4_stop.site_ordinary n U0 c Site)).
   + exact (lin3ya5_kstop.free_of_exit n TD _ _ K Cb Lm RC Sg Ex U).
 - intros Od Ca Og. split;[exact Sz|]. exists (fun U0=>TD (lin3x05_site.occRear k U0)). split.
   + unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (Law _ c (lin3xs4_stop.site_occupied n U0 c Site)).
   + exact (lin3ya5_kstop.occ_of_exit n TD _ _ K Cb Lm Od Ca Og Ex U).
 - intro Fi. split;[exact Sz|]. exists (fun U0=>TD (lin3e787_visit.lastRear k U0)). split.
   + unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (Law _ c (lin3xs4_stop.site_ordinary n U0 c Site)).
   + exact (lin3ya5_kstop.first_of_exit n TD _ _ K Cb Lm Fi Ex U).
Qed.
Definition twoKid n e0 es : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in let a0:=lin3h94_tail.trailIndexO k false (19+4*q) in
 h=20+4*q /\ a=a0+2 /\ t=S (3+2*(q+2)) /\ v=lin3e37_lean.L6K k /\
 (4<=a0 /\ lin3e368_origin.firstIndex false (19+4*q)=lin3e36_res.i0K k+a0 /\ 2*(20+4*q)+4<=lin3e137_cnt.cntA (S n) false /\
  lin3xe0_trail.seriesL k t (lin3h94_tail.tailSeedO false (S n)+1) (lin3h94_tail.turnsLeftO false (S n) (19+4*q)) (lin3e108_l1s.trlO k (lin3e36_res.i0K k+(a0+2-2)) t (lin3e37_lean.L6K k) [] (lin3h94_fold.finalPlanO false n (20+4*q)))) /\
 exists w,R=lin3yb2_route.lateRearT k (T0 k) e0 es w (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear) /\ lin3xv3_num.gapSizeR k w.
Section Late.
Variables (n z e0:nat) (es:list nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Win : nestW k e0 es (T0 k).
Lemma turns_up : lin3e705_end.turnsLeft (S n) (19+4*q)=uS n+3.
Proof.
 pose proof (lin3f01_site.last_room n ltac:(fold k;clear -Kz;lia)) as Rm. fold k q in Rm. unfold uS,lin3e705_gate.tailPairs. fold k q.
 destruct (lin3e705_end.turns_spec (S n) (19+4*q) ltac:(clear -Rm;lia)) as (_ & L1). destruct (lin3e705_end.turns_spec (S n) (18+4*S q) ltac:(clear -Rm;lia)) as (_ & L2). clear -L1 L2. lia.
Qed.
Theorem two_exit_kid : lin3ya5_kstop.trailExitS n (twoKid n e0 es) (19+4*q) (2*PK k+4).
Proof.
 assert (K7:7<=k) by (clear - Kz;lia). unfold lin3ya5_kstop.trailExitS. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold twoKid in TD. cbv zeta in TD. fold k q in TD. set (a0:=lin3h94_tail.trailIndexO k false (19+4*q)) in *.
 destruct TD as (-> & -> & -> & -> & (A4 & X & N & Ser) & w & -> & Gs).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3w60_step.uS_four n z Kz) as U4. destruct (lin3ya5_kid.head_turns n z Kz) as (_ & _ & Qs). fold k q in Qs.
 destruct (lin3yb2_reg.two_meter k K7) as (Ex & _). fold q in Ex.
 pose proof turns_up as Tu. pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 destruct (lin3e705_end.turns_spec (S n) (19+4*q) ltac:(clear -N;lia)) as (_ & Tl).
 assert (Ub:4<=lin3h94_tail.turnsLeftO false (S n) (19+4*q)<=P0K k).
 { change (lin3h94_tail.turnsLeftO false (S n) (19+4*q)) with (lin3e705_end.turnsLeft (S n) (19+4*q)). split;[rewrite Tu;clear -U4;lia|clear -Tl Cs;lia]. }
 pose proof (lin3yb2_route.late_land false n (route_kid n K7 Ev Lc) Fb (19+4*q) a0 (S (3+2*(q+2))) (20+8*(q+2)+2) (S (3+2*(q+2))+2) e0 es w (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)
   K7 A4 X N ltac:(clear;lia) Ex Win Ser Ub ltac:(fold k;clear -Qs;lia) Gs) as T. fold k in T.
 change (kidLand n Fb (20+4*q) (a0+2) (S (3+2*(q+2))) (lin3e37_lean.L6K k) (lin3yb2_route.lateRearT k (T0 k) e0 es w (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear))
   (lin3yb2_route.lateP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (19+4*q)) (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in T.
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq). set (u:=lin3e705_end.turnsLeft (S n) (19+4*q)) in *.
 assert (W:lin3yb2_route.lateW (route_kid n K7 Ev Lc) u (S (3+2*(q+2)))=u*(PK k+3)+2*PK k+2*q+14).
 { unfold lin3yb2_route.lateW,route_kid. cbn [rt_w rt_f rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold lin3yb2_route.lateP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XV,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Qs. lia.
Qed.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo.
Hypothesis Lo : (60*(1021*lin3e699_pin.measured k q)<13*2^pK k)%Z.
Theorem two_site : siteLaw n (twoKid n e0 es).
Proof.
 intros rear c (Test & Site). assert (K:7<=k) by (clear - Kz;lia). fold k q in Test,Site. rewrite Stop in Test,Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3yb2_reg.two_meter k K) as (_ & Y). fold q in Y.
 destruct (lin3yb2_route.two_pair n q rear e0 es c K eq_refl Test ltac:(fold k;rewrite Y;exact Lo) Win Site) as (mid & w & Run & Gs & At & Ser & A4 & X & N & _).
 fold k in Run,Gs,At,Ser,A4,X,N. set (a0:=lin3h94_tail.trailIndexO k false (19+4*q)) in *. change (S (19+4*q)) with (20+4*q) in At,Ser,N.
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (20+4*q) (a0+2) (S (3+2*(q+2))) _ _ mid E One ltac:(unfold lin3e368_origin.firstIndex,lin3e368_origin.origin in *;clear -X;fold k;lia) N At) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj (N.le_refl _) F)].
 unfold twoKid. cbv zeta. fold k q a0. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (conj A4 (conj X (conj N Ser)))|]. exists w. exact (conj eq_refl Gs).
Qed.
Hypothesis Pk : (64<=pK k)%Z.
Theorem two_kid : lin3ya8_z_xu1_kid.StopM n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)).
Proof.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 apply (kid_parts n (twoKid n e0 es) lin3y03_num.Two);[fold k;clear -Kz;lia|exact Pk|cbn [lin3y03_kid.cbOf];fold k;clear;lia|cbn [lin3y03_kid.hhOf];fold k q;rewrite turns_up;clear -U4;lia|exact two_exit_kid|exact two_site].
Qed.
Theorem two_free : rootCase k (rootDate k) -> seedGap k -> lin3ya8_z_xs4_kid.KidStop n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)). Proof. exact (proj1 two_kid). Qed.
Theorem two_occ : rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)). Proof. exact (proj1 (proj2 two_kid)). Qed.
Theorem two_first : rootFirst k (rootDate k) -> lin3ya8_z_xs9_kid.StopAny n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)). Proof. exact (proj2 (proj2 two_kid)). Qed.
(* the rear form that lin3ya4 reads at a short occupied root *)
Theorem two_rear : lin3ya4_rear0.RearStop n (19+4*q) (2*PK k+4).
Proof.
 pose proof (lin3w60_step.uS_four n z Kz) as U4. assert (K:7<=k) by (clear -Kz;lia).
 apply (lin3ya4_rear4.rear_exitS n z Kz Pk (twoKid n e0 es) (19+4*q) (2*PK k+4) (lin3xs4_kid.sizes_of n lin3y03_num.Two K) ltac:(fold k;clear;lia) ltac:(fold k q;rewrite turns_up;clear -U4;lia) two_exit_kid two_site).
Qed.
End Late.
(* CrossFour's part again, the same type as lin3ya9_lkid.late_kid, through kid_parts *)
Theorem late_kid_again n z e0 es : level n=z+7 -> level n mod 4=0 -> nestW (level n) e0 es (lin3e83_law.tokJ (level n) (lin3e368_origin.firstIndex false (18+4*lastTurn (level n))+6) (S (S (3+2*(lastTurn (level n)+2)))+2)) ->
 lin3e787_stop.chooseStop (level n) (lastTurn (level n))=lin3e787_stop.CrossFour -> (60*(1021*256*1021*lin3e699_pin.measured (level n) (lastTurn (level n)))<13*2^pK (level n))%Z -> (64<=pK (level n))%Z ->
 lin3ya8_z_xu1_kid.StopM n (hhOf lin3y03_num.Four (lastTurn (level n))) (cbOf lin3y03_num.Four (PK (level n))).
Proof.
 intros Kz K4 Win Stop Lo Pk. destruct (lin3ya5_kid.head_turns n z Kz) as (_ & Eu & _). pose proof (lin3w60_step.uS_four n z Kz) as U4.
 apply (kid_parts n (lin3ya9_lkid.lateKid n e0 es) lin3y03_num.Four);[clear -Kz;lia|exact Pk|apply le_n|cbn [lin3y03_kid.hhOf];rewrite Eu;clear -U4;lia| |].
 - exact (lin3ya9_lkid.late_exit_kid n z e0 es Kz K4 Win).
 - intros rear c Site. exact (lin3ya9_lkid.late_site n z e0 es Kz K4 Win Stop Lo rear c Site).
Qed.
