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
From L3 Require lin3xv3_site lin3xv3_cross lin3xv3_num lin3ya5_kid lin3h96_series lin3e92_crossz lin3e92_inv lin3e137_cnt lin3e368_origin lin3ya5_num lin3ya5_lift lin3ya5_site lin3ya5_route lin3ya5_reg lin3ya5_kstop lin3w60_step lin3e705_gate lin3h94_tail lin3e93_sweep lin3xs4_kid lin3ya8_z_xs4_kid lin3ya8_z_xs9_kid lin3ya8_z_xu1_kid lin3f02_last lin3f15_child lin3e105_skel lin3e51_wakef lin3w37_stop lin3f01_site lin3f01_enter.
Local Notation uS := lin3w60_step.uS.
Local Notation L6K k := (lin3e37_lean.L6K k).
Local Notation fourDrop := lin3xv3_site.fourDrop.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.

(* lin3ya9_kid: CROSSFOUR'S SHORTER CHILD ON THE CHILD ROUTE (k = 0 mod 4), 19208/4091 <= R <= 5: the route law lin3ya5_route.quad_route at route_kid (head digit x = 0, either parity of the last turn),
   the site from lin3xv3_site.four_drops, the three ends of lin3ya5_kstop.  Exit KV, digit 0.  Size stated as stop Four: head 21+4q, 4*PK+9.
   Test: fourDrop k q, the one of lin3xv3_stop on pinch and fold.  The parts are KidStop, KidStopO, StopAny (StopM is their product).  Over the base, no level cap. *)
Definition crossKid n : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in
 h=22+4*q /\ a=lin3h94_tail.trailIndexO k false h /\ t=S (S (3+2*(q+2))) /\ v=L6K k /\
 (4<=a /\ lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a /\ lin3e92_inv.expOK (lin3e36_res.i0K k+(a-2)) (2+t) /\
  (2^pK k<=5*lin3e83_law.Yq k (lin3e36_res.i0K k+(a-2)) (2+t))%Z /\ (lin3e92_crossz.capK k<=lin3e83_law.tokJ k (lin3e36_res.i0K k+(a-2)) (t+1))%Z) /\
 exists vs g p rest G0 Rt,R=lin3e20_zone.trailRuns (vs++[g]) Rt /\ lin3xv3_num.dropsRearR k vs g p rest Rt (lin3f01_enter.olderRuns k G0 (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) /\
  lin3f15_child.rearPrice k G0 /\ lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK k+3))=3.
Theorem cross_exit_kid n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3ya5_kstop.trailExitS n (crossKid n) (21+4*q) (4*PK k+9).
Proof.
 intros k q Kz K4. assert (K7:7<=k) by (clear - Kz;lia). unfold lin3ya5_kstop.trailExitS. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold crossKid in TD. cbv zeta in TD. fold k q in TD. destruct TD as (Eh & Ea & Et & Ev0 & (A4 & X & Ex & P5 & Cap) & vs & g & p & rest & G0 & Rt & ER & Rear & RP & RN).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold k q in Cnt.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 destruct (lin3ya5_kid.head_turns n z Kz) as (Eu & Eu1 & Qs). fold k q in Eu,Eu1,Qs. rewrite <-Eh in Eu.
 assert (N:2*h+4<=lin3e137_cnt.cntA (S n) false) by (clear -Cnt Eh;lia).
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (lin3xv3_cross.cross_series false n h t v) as Se. cbv zeta in Se. fold k in Se. rewrite <-Ea in Se.
 destruct (Se A4 X N ltac:(rewrite Et;clear;lia) Ex ltac:(clear -P5 Pos;lia) Cap Pay) as (Ser & _ & _). clear Se.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 assert (Sm:2*t+2*uS n<=lin3e137_cnt.cntA (S n) false+2).
 { rewrite <-Eu. destruct (lin3e705_end.turns_spec (S n) h N) as (_ & L). clear -L X A4 Ex N Ea Et Eh. unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase in *. unfold lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 pose proof (lin3ya5_route.quad_route false n (route_kid n K7 Ev Lc) Fb h a t v vs g p rest G0 Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 change (lin3h94_tail.turnsLeftO false (S n) h) with (lin3e705_end.turnsLeft (S n) h) in T,Ser. rewrite Eu in T,Ser.
 specialize (T A4 X N Ser ltac:(clear -Sm Cs U4;lia) ltac:(clear -Sm Cs U4 Et;lia) ltac:(rewrite Ev0;exact (lin3xu9_two.lean_broad k K7)) (lin3ya5_lift.rear_side _ _ _ _ _ _ _ _ Rear) RP RN).
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq).
 assert (W:lin3ya5_route.quadW (route_kid n K7 Ev Lc) (uS n) t=uS n*(PK k+3)+5*PK k+2*q+23+(if lin3e709_walk.lastSide false (uS n) then 0 else 1)).
 { unfold lin3ya5_route.quadW,lin3ya5_route.sideR,route_kid. cbn [rt_w rt_f rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. rewrite Et. clear. destruct (lin3e709_walk.lastSide false (uS n));lia. }
 unfold lin3ya5_route.quadP in Qe. rewrite W in Qe. subst R.
 exists e. eexists. exists 3,lin3x04_pass.XV,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Eu1. clear - Qs. destruct (lin3e709_walk.lastSide false (uS n));lia.
Qed.
Theorem cross_site n z rear c : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> fourDrop k q -> lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,crossKid n rear h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros k q Kz Four Stop B (_ & Site). assert (K:7<=k) by (clear - Kz;lia). fold k q in Site.
 rewrite Stop in Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3xv3_site.four_drops n q rear c K eq_refl Stop B Site) as (vs & g & p & rest & Rt & G0 & mid & Run & _ & Rear & RP & RN & A4 & X & Ex & P5 & Cap & At).
 fold k in Rear,RP,RN,A4,X,Ex,P5,Cap,At.
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room.
 change (S (S (S (S (18+4*q))))) with (22+4*q) in A4,X,Ex,P5,Cap,At.
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (22+4*q) _ (S (S (3+2*(q+2)))) (L6K k) _ mid E One X ltac:(clear - Room;lia) At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj (N.le_refl _) F)].
 unfold crossKid. cbv zeta. fold k q. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (conj A4 (conj X (conj Ex (conj P5 Cap))))|].
 exists vs. exists g. exists p. exists rest. exists G0. exists Rt. split;[reflexivity|]. split;[exact Rear|]. split;[exact RP|exact RN].
Qed.
(* the three roots, one theorem each *)
Theorem cross_free n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> fourDrop k q ->
 rootCase k (rootDate k) -> seedGap k -> lin3ya8_z_xs4_kid.KidStop n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof.
 intros k q Ek K4 Pk St B RC Sg. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (cross_exit_kid n z Ek K4) as Ex. cbv zeta in Ex. fold k q in Ex.
 destruct (lin3ya5_kid.head_turns n z Ek) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Ek) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (lin3xs4_kid.sizes_of n lin3y03_num.Four K) as Sz. fold k q in Sz.
 split;[exact Sz|]. exists (fun U0=>crossKid n (lin3e787_visit.lastRear k U0)). split.
 - unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (cross_site n z _ c Ek K4 St B (lin3xs4_stop.site_ordinary n U0 c Site)).
 - exact (lin3ya5_kstop.free_of_exit n (crossKid n) _ _ K (le_n _) Lm RC Sg Ex U).
Qed.
Theorem cross_occ n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> fourDrop k q ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof.
 intros k q Ek K4 Pk St B Od Ca Og. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (cross_exit_kid n z Ek K4) as Ex. cbv zeta in Ex. fold k q in Ex.
 destruct (lin3ya5_kid.head_turns n z Ek) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Ek) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (lin3xs4_kid.sizes_of n lin3y03_num.Four K) as Sz. fold k q in Sz.
 split;[exact Sz|]. exists (fun U0=>crossKid n (lin3x05_site.occRear k U0)). split.
 - unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (cross_site n z _ c Ek K4 St B (lin3xs4_stop.site_occupied n U0 c Site)).
 - exact (lin3ya5_kstop.occ_of_exit n (crossKid n) _ _ K (le_n _) Lm Od Ca Og Ex U).
Qed.
Theorem cross_first n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> fourDrop k q ->
 rootFirst k (rootDate k) -> lin3ya8_z_xs9_kid.StopAny n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof.
 intros k q Ek K4 Pk St B Fi. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (cross_exit_kid n z Ek K4) as Ex. cbv zeta in Ex. fold k q in Ex.
 destruct (lin3ya5_kid.head_turns n z Ek) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Ek) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (lin3xs4_kid.sizes_of n lin3y03_num.Four K) as Sz. fold k q in Sz.
 split;[exact Sz|]. exists (fun U0=>crossKid n (lin3e787_visit.lastRear k U0)). split.
 - unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (cross_site n z _ c Ek K4 St B (lin3xs4_stop.site_ordinary n U0 c Site)).
 - exact (lin3ya5_kstop.first_of_exit n (crossKid n) _ _ K (le_n _) Lm Fi Ex U).
Qed.
Theorem cross_kid n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> fourDrop k q ->
 lin3ya8_z_xu1_kid.StopM n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof.
 intros k q Ek K4 Pk St B. split;[|split];[exact (cross_free n z Ek K4 Pk St B)|exact (cross_occ n z Ek K4 Pk St B)|exact (cross_first n z Ek K4 Pk St B)].
Qed.
