(* lin3ya8_z_xu9_kid: lin3xu9_kid over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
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
Theorem drop_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3xu9_reg.dropTwo k q -> 4<=lin3e705_end.turnsLeft (S n) (20+4*q) ->
 lin3xs6_z_x48_gstop.trailExitG n (dropTail n) (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 B U4. unfold lin3xs6_z_x48_gstop.trailExitG. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold dropTail in TD. cbv zeta in TD. fold k q in TD. destruct TD as (-> & -> & -> & Bv & vs & g & p & rest & Rt & -> & Rear).
 split;[reflexivity|].
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 pose proof (proj1 (lin3e700_space.room_to_cross n K7)) as L. fold k q in L.
 pose proof (lin3xu9_two.choice_stop k q K7 eq_refl (lin3xu9_reg.drop_choice k K7 B)) as Test.
 pose proof (lin3ya8_z_xu9_two.any_drops false n (route_kid n K7 Ev Lc) Fb q v vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];lia).
 rewrite Ej,Ed in T.
 change (S (S (lin3h05_origin.pairsO false q))) with (20+4*q) in T.
 specialize (T L Room2 Test U4 Pay Bv Rear).
 change (kidLand n Fb (20+4*q) (lin3f01_enter.trailIndex k (20+4*q)) (S (3+2*(q+2))) v (lin3e20_zone.trailRuns (vs++[g]) Rt)
   (lin3ya8_z_xu9_route.dropsP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (20+4*q)) (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in T.
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 set (u:=lin3e705_end.turnsLeft (S n) (20+4*q)) in *.
 assert (W:lin3ya8_z_xu9_route.dropsW (route_kid n K7 Ev Lc) u (S (3+2*(q+2)))=u*(PK k+3)+3*PK k+7+S (3+2*(q+2))+(if Nat.even u then 0 else 1)).
 { unfold lin3ya8_z_xu9_route.dropsW,route_kid. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO,lin3e709_walk.lastSide.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. destruct (Nat.even u);cbn [xorb];lia. }
 unfold lin3ya8_z_xu9_route.dropsP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Cs Room2. destruct (Nat.even u);lia.
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis B : lin3xu9_reg.dropTwo k q.
Lemma drop_parts : 4<=lin3e705_end.turnsLeft (S n) (20+4*q) /\ lin3xs6_z_x48_gstop.trailExitG n (dropTail n) (20+4*q) (3*PK k+8).
Proof.
 assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20. cbv zeta in U20.
 split;[exact U20|exact (drop_exit_kid n K K4 B U20)].
Qed.
Theorem kid_drop_site : lin3w37_stop.siteLawX n (fun U=>dropTail n (lin3e787_visit.lastRear k U)).
Proof. assert (K:7<=k) by (clear -Ek;lia). unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (site_law_drops n _ c K K4 B (lin3xs4_stop.site_ordinary n U0 c Site)). Qed.
Theorem kid_drop : rootCase k (rootDate k) -> seedGap k ->
 lin3w37_stop.siteLawX n (fun U=>dropTail n (lin3e787_visit.lastRear k U)) /\ lin3xs6_z_w37_stop.childStopX n (fun U=>dropTail n (lin3e787_visit.lastRear k U)) (20+4*q) (3*PK k+8).
Proof.
 intros RC Sg. assert (K:7<=k) by (clear -Ek;lia). destruct drop_parts as (U & Ex).
 split.
 - exact kid_drop_site.
 - exact (lin3ya8_z_xu4_kstop.stop_of_exitX n (dropTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) RC Sg Ex U).
Qed.
Theorem kid_drop_first : rootFirst k (rootDate k) -> lin3xs6_z_x48_gstop.childStopTG n (dropTail n) (20+4*q) (3*PK k+8).
Proof.
 intro Fi. assert (K:7<=k) by (clear -Ek;lia). destruct drop_parts as (U & Ex).
 exact (lin3xs6_z_x48_gstop.stopT_of_exitG n (dropTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) Fi Ex U).
Qed.
Theorem kid_drop_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3ex4_ostop.siteLawOX n (fun U=>dropTail n (lin3x05_site.occRear k U)) /\ lin3xs6_z_ex4_ostop.childStopOX n (fun U=>dropTail n (lin3x05_site.occRear k U)) (20+4*q) (3*PK k+8).
Proof.
 intros Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). destruct drop_parts as (U & Ex).
 split.
 - unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (site_law_drops n _ c K K4 B (lin3xs4_stop.site_occupied n U0 c Site)).
 - exact (lin3ya8_z_xu4_kstopo.stop_of_exitOX n (dropTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) Odd Ca Og Ex U).
Qed.
End Stop.
