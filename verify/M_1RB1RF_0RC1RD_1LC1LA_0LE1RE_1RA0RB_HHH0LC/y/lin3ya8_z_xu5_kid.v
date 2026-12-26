(* lin3ya8_z_xu5_kid: lin3xu5_kid over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e699_pin lin3e705_end lin3f11_child lin3f11_walk lin3h94_tail.
From L3 Require lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e787_stop lin3e787_visit lin3e83_law lin3e9_unit lin3f01_site lin3f02_site lin3f18_sweep lin3f27_link lin3i22_rear lin3v05_end lin3v19_floor lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_w14_stop lin3w23_marker lin3xs6_z_w37_stop lin3w48_c_w14_facts lin3xs6_z_x04_exits lin3x04_site lin3x04_stop lin3xs6_z_x04_stop lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3y03_kid lin3y03_num.
From L3 Require lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3x04_site lin3x04_stop lin3xs6_z_x04_stop lin3xs6_z_w14_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3ex4_kid lin3xs6_z_ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3w23_marker lin3xt6_core.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route lin3xt6_three lin3ya3_z_xt6_three lin3ya8_z_xt6_three.
From L3 Require lin3xt4_gap lin3ya8_z_xt4_gap lin3ya8_z_xu5_reg lin3xu5_stop lin3x04_pass lin3e709_walk lin3xs4_kid lin3ya8_z_xs4_kid.
From L3 Require Import lin3xu5_kid.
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
Local Notation CrossOne := lin3e787_stop.CrossOne.
Theorem one_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3xu5_stop.oneLeanP k -> 4<=lin3e705_end.turnsLeft (S n) (18+4*q) ->
 lin3xs6_z_x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 (Stop & Edge) U4. fold q in Stop,Edge. unfold lin3xs6_z_x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 destruct (lin3ya8_z_xu5_reg.one_facts n rear h a t g R K7 Stop Edge TD) as (Eh & _ & Et & HR & L). fold k q in Eh,Et,HR,L.
 specialize (L U4 (route_kid n K7 Ev Lc) Fb).
 change (kidLand n Fb h a t g R (lin3ya8_z_xt4_gap.gapP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q)) t) R) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 split;[exact Eh|]. rewrite <-Eh in Qe,U4.
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 set (u:=lin3e705_end.turnsLeft (S n) h) in *.
 assert (W:lin3ya8_z_xt4_gap.gapW (route_kid n K7 Ev Lc) u t=u*(PK k+3)+(PK k+4)+t-(if lin3e709_walk.lastSide false u then 0 else 1)).
 { unfold lin3ya8_z_xt4_gap.gapW,route_kid. cbn [rt_w rt_x rt_f]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k.
   cbn [lin3xt6_core.offX]. unfold lin3f11_walk.offM,lin3xt4_gap.endS,lin3e709_walk.lastSide. destruct (Nat.even u);cbn [xorb];clear;lia. }
 unfold lin3ya8_z_xt4_gap.gapP in Qe. rewrite W in Qe. cbn [rt_r rt_x rt_f route_kid] in Qe. fold k in Qe.
 exists e,(u*(PK k+3)+(PK k+4)+t-(if lin3e709_walk.lastSide false u then 0 else 1)),3,(if lin3e709_walk.lastSide false u then lin3x04_pass.XV else lin3x04_pass.XE),obj,len.
 split;[exact Step|]. split;[destruct (lin3e709_walk.lastSide false u);exact Qe|]. split;[left;reflexivity|].
 split;[|rewrite Eq,HR;reflexivity].
 rewrite Et. clear - Cs Room2 K7. destruct (lin3e709_walk.lastSide false u);lia.
Qed.
Theorem one_exit_whole n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossOne -> 4<=lin3e705_end.turnsLeft (S n) (18+4*q) ->
 lin3xs6_z_x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 Stop U4.
 destruct (Z_lt_le_dec (15*lin3e699_pin.measured k q) (4*2^pK k)) as [Ed|Ed].
 - exact (one_exit_kid n K7 K4 (conj Stop Ed) U4).
 - exact (lin3xs6_z_x04_exits.one_exit n K7 K4 Stop (or_intror Ed) U4).
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis Cs : lin3e787_stop.chooseStop k q=CrossOne.
Lemma one_parts : 7<=k /\ PK k+4<=4*PK k+9 /\ 4<=lin3e705_end.turnsLeft (S n) (18+4*q) /\ lin3xs6_z_x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3x04_stop.turns_any n z (18+4*q) Ek ltac:(clear;fold k q;lia)) as U18. cbv zeta in U18.
 split;[exact K|]. split;[generalize (PK k);clear;intros;lia|]. split;[exact U18|exact (one_exit_whole n K K4 Cs U18)].
Qed.
Theorem kid_one : rootCase k (rootDate k) -> seedGap k -> lin3ya8_z_xs4_kid.KidStop n (18+4*q) (PK k+4).
Proof.
 intros RC Sg. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.One K)|].
 exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) CrossOne).
 split;[exact (site_law_one n K K4 Cs)|].
 exact (lin3xs6_z_w37_stop.stop_of_mode n CrossOne _ _ (lin3xs6_z_x04_stop.stop_of_exit n _ _ _ K Cb (lin3w23_marker.last_marker k K Pk) RC Sg Ex U)).
Qed.
Theorem kid_one_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossOne /\ lin3xs6_z_w14_stop.childStopT n CrossOne (18+4*q) (PK k+4).
Proof.
 intro Fi. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (site_law_one n K K4 Cs)|]. exact (lin3xs6_z_w14_stop.stopT_of_exit n _ _ _ K Cb (lin3w23_marker.last_marker k K Pk) Fi Ex U).
Qed.
Theorem kid_one_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3ya8_z_xs4_kid.KidStopO n (18+4*q) (PK k+4).
Proof.
 intros Odd Ca Og. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.One K)|].
 exact (lin3ya8_z_xs4_kid.ostop_of_mode n CrossOne _ _ (occ_law_one n K K4 Cs) (lin3xs6_z_x05_child.stop_of_exitO n _ _ _ K Cb (lin3w23_marker.last_marker k K Pk) Odd Ca Og Ex U)).
Qed.
End Stop.
