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
From L3 Require lin3yb2_kid lin3yb3_site lin3yb3_route lin3yb3_reg lin3ya9_kid lin3xw6c_site lin3ya4_rear0 lin3ya4_rear4 lin3f02_last lin3f15_child lin3xv3_num lin3f01_enter lin3x04_stop.
(* lin3yb3_kid: THE UPPER BAND 75/16 < R <= 5 ON THE CHILD ROUTE (k = 0 mod 4), both stops: the parts of StopM and the rear form of the short occupied root.
   twoTailR    : CrossTwo behind the cascade, the word with the weak price;  two_exitH its exit XK (size stated as stop Three: 20+4q, 3*PK+8, as lin3xu9_kid.dropTail);  two_siteH the site.
   four_siteH  : lin3ya9_kid.crossKid from the site in the band (lin3xw6c_site.four_dropsA); its exit lin3ya9_kid.cross_exit_kid has no band.
   two_kidH, four_kidH : StopM (free, occupied, First);  two_rearH, four_rearH : lin3ya4_rear0.RearStop.  No test, no level cap. *)
Local Notation siteLaw n TD := (forall rear c,lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->+ dst /\ exists h a t g R,TD rear h a t g R /\ (lin3e37_lean.L6K (level n)<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG (level n) g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst).
Definition twoTailR n : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in
 h=20+4*q /\ a=lin3h94_tail.trailIndexO k false h /\ t=S (3+2*(q+2)) /\ v=lin3e37_lean.L6K k /\ lin3yb3_route.dropFacts false n h a t /\
 exists vs g p rest Rt,R=lin3e20_zone.trailRuns (vs++[g]) Rt /\ lin3xv3_num.dropsRearR k vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear).
Theorem two_exitH n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> lin3ya5_kstop.trailExitS n (twoTailR n) (20+4*q) (3*PK k+8).
Proof.
 intros k q Kz K4. assert (K7:7<=k) by (clear - Kz;lia). unfold lin3ya5_kstop.trailExitS. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold twoTailR in TD. cbv zeta in TD. fold k q in TD. destruct TD as (Eh & Ea & Et & Ev0 & Fa & vs & g & p & rest & Rt & ER & Rear).
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Kz ltac:(clear;fold k q;lia)) as U4. cbv zeta in U4.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 subst h v R.
 pose proof (lin3yb3_route.drops_landR false n (route_kid n K7 Ev Lc) Fb (20+4*q) a t vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear) Ea K7 ltac:(rewrite Et;clear;lia) U4 Fa Rear) as T.
 cbv zeta in T. fold k in T.
 change (kidLand n Fb (20+4*q) a t (lin3e37_lean.L6K k) (lin3e20_zone.trailRuns (vs++[g]) Rt)
   (lin3ya8_z_xu9_route.dropsP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (20+4*q)) t) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in T.
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 set (u:=lin3e705_end.turnsLeft (S n) (20+4*q)) in *.
 assert (W:lin3ya8_z_xu9_route.dropsW (route_kid n K7 Ev Lc) u t=u*(PK k+3)+3*PK k+7+t+(if Nat.even u then 0 else 1)).
 { unfold lin3ya8_z_xu9_route.dropsW,route_kid. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO,lin3e709_walk.lastSide.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. destruct (Nat.even u);cbn [xorb];lia. }
 unfold lin3ya8_z_xu9_route.dropsP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Et. clear - Cs Room2. destruct (Nat.even u);lia.
Qed.
Theorem two_siteH n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3yb3_reg.twoHigh k q -> siteLaw n (twoTailR n).
Proof.
 intros k q Kz K4 Stop (B1 & _) rear c (Test & Site). cbv zeta in B1. assert (K:7<=k) by (clear - Kz;lia). fold k q in Test,Site. rewrite Stop in Test,Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3yb2_reg.two_meter k K) as (_ & Y). fold q in Y.
 destruct (lin3yb3_site.two_pairH n q rear c K eq_refl Test ltac:(fold k;rewrite Y;exact B1) Site) as (vs & g & p & rest & Rt & mid & Run & Rear & A4 & X & N & _ & Ex & P5 & Cap & At).
 fold k in Rear,A4,X,Ex,P5,Cap,At.
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (20+4*q) _ (S (3+2*(q+2))) (lin3e37_lean.L6K k) _ mid E One X N At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj (N.le_refl _) F)].
 unfold twoTailR. cbv zeta. fold k q. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (conj A4 (conj X (conj N (conj Ex (conj P5 Cap)))))|]. exists vs,g,p,rest,Rt. exact (conj eq_refl Rear).
Qed.
Theorem four_siteH n z rear c : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> lin3xw6c_site.fourHigh k q -> lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,lin3ya9_kid.crossKid n rear h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros k q Kz Four Stop B (_ & Site). assert (K:7<=k) by (clear - Kz;lia). fold k q in Site.
 rewrite Stop in Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3xw6c_site.four_dropsA n q rear c K eq_refl Stop B Site) as (vs & g & p & rest & Rt & G0 & mid & Run & _ & Rear & RP & RN & A4 & X & Ex & P5 & Cap & At).
 fold k in Rear,RP,RN,A4,X,Ex,P5,Cap,At.
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room.
 change (S (S (S (S (18+4*q))))) with (22+4*q) in A4,X,Ex,P5,Cap,At.
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (22+4*q) _ (S (S (3+2*(q+2)))) (lin3e37_lean.L6K k) _ mid E One X ltac:(clear - Room;lia) At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj (N.le_refl _) F)].
 unfold lin3ya9_kid.crossKid. cbv zeta. fold k q. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (conj A4 (conj X (conj Ex (conj P5 Cap))))|].
 exists vs. exists g. exists p. exists rest. exists G0. exists Rt. split;[reflexivity|]. split;[exact Rear|]. split;[exact RP|exact RN].
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Theorem two_kidH : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3yb3_reg.twoHigh k q -> lin3ya8_z_xu1_kid.StopM n (hhOf lin3y03_num.Three q) (cbOf lin3y03_num.Three (PK k)).
Proof.
 intros St B. pose proof (lin3x04_stop.turns_any n z (20+4*q) Kz ltac:(clear;fold k q;lia)) as U4. cbv zeta in U4.
 exact (lin3yb2_kid.kid_parts n (twoTailR n) lin3y03_num.Three ltac:(fold k;clear -Kz;lia) Pk ltac:(cbn [lin3y03_kid.cbOf];fold k;clear;lia) U4 (two_exitH n z Kz K4) (two_siteH n z Kz K4 St B)).
Qed.
Theorem two_rearH : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3yb3_reg.twoHigh k q -> lin3ya4_rear0.RearStop n (20+4*q) (3*PK k+8).
Proof.
 intros St B. pose proof (lin3x04_stop.turns_any n z (20+4*q) Kz ltac:(clear;fold k q;lia)) as U4. cbv zeta in U4.
 exact (lin3ya4_rear4.rear_exitS n z Kz Pk (twoTailR n) (20+4*q) (3*PK k+8) (lin3xs4_kid.sizes_of n lin3y03_num.Three ltac:(fold k;clear -Kz;lia)) ltac:(fold k;clear;lia) U4 (two_exitH n z Kz K4) (two_siteH n z Kz K4 St B)).
Qed.
Lemma four_turns : 4<=lin3e705_end.turnsLeft (S n) (21+4*q).
Proof. destruct (lin3ya5_kid.head_turns n z Kz) as (_ & Eu & _). fold k q in Eu. rewrite Eu. pose proof (lin3w60_step.uS_four n z Kz) as U4. clear -U4. lia. Qed.
Theorem four_kidH : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> lin3xw6c_site.fourHigh k q -> lin3ya8_z_xu1_kid.StopM n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof.
 intros St B.
 exact (lin3yb2_kid.kid_parts n (lin3ya9_kid.crossKid n) lin3y03_num.Four ltac:(fold k;clear -Kz;lia) Pk (le_n _) four_turns (lin3ya9_kid.cross_exit_kid n z Kz K4) (fun rear c=>four_siteH n z rear c Kz K4 St B)).
Qed.
Theorem four_rearH : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> lin3xw6c_site.fourHigh k q -> lin3ya4_rear0.RearStop n (21+4*q) (4*PK k+9).
Proof.
 intros St B.
 exact (lin3ya4_rear4.rear_exitS n z Kz Pk (lin3ya9_kid.crossKid n) (21+4*q) (4*PK k+9) (lin3xs4_kid.sizes_of n lin3y03_num.Four ltac:(fold k;clear -Kz;lia)) (le_n _) four_turns (lin3ya9_kid.cross_exit_kid n z Kz K4) (fun rear c=>four_siteH n z rear c Kz K4 St B)).
Qed.
End Stop.
