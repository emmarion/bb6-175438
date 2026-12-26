(* lin3ya8_z_xt6_kid: lin3xt6_kid over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e705_end lin3e712_rest lin3f11_child lin3h94_tail lin3x04_pass.
From L3 Require lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e700_space lin3e729_caller lin3e756_wide lin3e785_join lin3e787_stop lin3e787_visit lin3e83_law lin3e9_unit lin3f01_site lin3f02_site lin3f18_sweep lin3f27_link lin3i22_rear lin3v05_end lin3v19_floor lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_w14_stop lin3w23_marker lin3w37_stop lin3xs6_z_w37_stop lin3w48_c_w14_facts lin3xs6_z_x04_exits lin3x04_site lin3x04_stop lin3xs6_z_x04_stop lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3y03_kid.
From L3 Require lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3x04_site lin3x04_stop lin3xs6_z_x04_stop lin3xs6_z_w14_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3ex4_kid lin3xs6_z_ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3w23_marker lin3xp0_stop lin3xp0_site lin3xp0_read.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route lin3xt6_three lin3ya3_z_xt6_three lin3ya8_z_xt6_three.
From L3 Require Import lin3xt6_kid.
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
Theorem three_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_read.leanBandX n -> 4<=lin3e705_end.turnsLeft (S n) (20+4*q) ->
 lin3xs6_z_x04_exits.trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 Stop (Gd & Lh & Lr) U4. cbv zeta in Lh,Lr. fold k q in Gd,Lh,Lr. unfold lin3xs6_z_x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 assert (H:18+4*q+2=20+4*q) by (clear;lia).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (three_exit_route n (route_kid n K7 Ev Lc) q rear h a t g R Fb) as X. cbv zeta in X. fold k in X.
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 destruct (X K7 eq_refl Stop Gd Lh Lr (lin3e700_space.room_to_cross n K7) Room2 ltac:(rewrite H;exact U4) TD Pay) as (Eh & Et & L). clear X.
 split;[exact (eq_trans Eh H)|].
 change (kidLand n Fb h a t g R (outP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2))) 3) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 assert (W:outW (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2)))=lin3e705_end.turnsLeft (S n) h*(PK k+3)+(3*PK k+8)+S (3+2*(q+2))).
 { rewrite <-Eh. unfold outW,route_kid. cbn [rt_w]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold outP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Cs Room2. lia.
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis Wd : lin3xp0_stop.threeWideP k.
Lemma strip_parts : lin3xp0_site.threeRoom n q /\ 4<=lin3e705_end.turnsLeft (S n) (20+4*q) /\ lin3xs6_z_x04_exits.trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 assert (K:7<=k) by (clear -Ek;lia). destruct Wd as (Cs & Ed). fold q in Cs,Ed.
 pose proof (lin3xp0_read.lean_strip n K Cs Ed) as Lb.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20. cbv zeta in U20.
 split;[exact (proj1 Lb)|]. split;[exact U20|exact (three_exit_kid n K K4 Cs Lb U20)].
Qed.
Theorem kid_strip : rootCase k (rootDate k) -> seedGap k ->
 exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3xs6_z_w37_stop.childStopX n TD (20+4*q) (3*PK k+8).
Proof.
 intros RC Sg. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) CrossThree).
 split;[exact (site_law_strip n K K4 (proj1 Wd) Gd)|].
 exact (lin3xs6_z_w37_stop.stop_of_mode n CrossThree _ _ (lin3xs6_z_x04_stop.stop_of_exit n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) RC Sg Ex U)).
Qed.
Theorem kid_strip_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossThree /\ lin3xs6_z_w14_stop.childStopT n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intro Fi. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 split;[exact (site_law_strip n K K4 (proj1 Wd) Gd)|]. exact (lin3xs6_z_w14_stop.stopT_of_exit n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) Fi Ex U).
Qed.
Theorem kid_strip_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n CrossThree /\ lin3xs6_z_x05_child.childStopO n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 split;[exact (occ_law_strip n K K4 (proj1 Wd) Gd)|]. exact (lin3xs6_z_x05_child.stop_of_exitO n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) Odd Ca Og Ex U).
Qed.
End Stop.
