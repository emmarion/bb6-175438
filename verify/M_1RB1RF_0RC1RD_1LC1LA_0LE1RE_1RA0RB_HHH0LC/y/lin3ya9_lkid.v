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
From L3 Require lin3ya9_plan lin3ya9_fread lin3xw6_chain lin3xw6_site lin3xw6_stop lin3xv8_fstep lin3xe0_trail lin3xs6_rel lin3xv3_lwin lin3e92_inv lin3e17_val lin3w48_c_w24_fold lin3v16_four lin3h94_fold lin3e714_reserve lin3f10_guard lin3xs6_z_f10_guard lin3xs6_z_e714_reserve lin3xv3_site lin3xv3_cross lin3xv3_num lin3ya5_kid lin3h96_series lin3e92_crossz lin3e92_inv lin3e137_cnt lin3e368_origin lin3ya5_num lin3ya5_lift lin3ya5_site lin3ya5_route lin3ya5_reg lin3ya5_kstop lin3w60_step lin3e705_gate lin3h94_tail lin3e93_sweep lin3xs4_kid lin3ya8_z_xs4_kid lin3ya8_z_xs9_kid lin3ya8_z_xu1_kid lin3f02_last lin3f15_child lin3e105_skel lin3e51_wakef lin3w37_stop lin3f01_site lin3f01_enter.
Local Notation uS := lin3w60_step.uS.
Local Notation L6K k := (lin3e37_lean.L6K k).
Local Notation fourDrop := lin3xv3_site.fourDrop.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.

(* lin3ya9_lkid: LATE AND NESTED LATE CROSSFOUR ON THE CHILD ROUTE (k = 0 mod 4), any nesting depth, any window of lin3xw6_chain.nestW (above 60/13): the reading lin3ya9_fread.fall_four at head digit x = 0,
   the site lin3xw6_site.tail_four_fall, which is an ordinary trail at pair 22+4q with the late object in the rear (lin3ya9_plan.late_ordinary), the three ends of lin3ya5_kstop.
   Exit K1, digit 1 (XK), residue 3; size as the lean CrossFour stop: head 21+4q, 4*PK+9.  Parts KidStop, KidStopO, StopAny.  No number test, no level cap. *)
Local Notation firstIndex := lin3e368_origin.firstIndex.
Local Notation T0 k := (lin3e83_law.tokJ k (firstIndex false (18+4*lastTurn k)+6) (S (S (3+2*(lastTurn k+2)))+2)).
Local Notation nestW := lin3xw6_chain.nestW.
(* the late object with everything behind it *)
Definition lateRear k e0 es w cr rear : list lin3b2_rle.run := let df:=lin3xv3_lwin.dfOf k (T0 k) in
 lin3xv8_fstep.fallObjE k (T0 k) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es)) []
  (lin3xw6_site.shortTrainN k (S (length es)) w (lin3f01_enter.olderRuns k cr (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k (lastTurn k)) rear))).
Definition lateKid n e0 es : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in let a0:=lin3f01_enter.trailIndex k (21+4*q) in
 h=22+4*q /\ a=a0+2 /\ t=S (S (3+2*(q+2))) /\ v=L6K k /\
 (4<=a0 /\ firstIndex false (21+4*q)=lin3e36_res.i0K k+a0 /\ lin3e92_inv.expOK (firstIndex false (18+4*q)+6) (t+2) /\
  lin3xe0_trail.seriesL k t (lin3e705_end.tailSeed (S n)+1) (lin3e705_end.turnsLeft (S n) (21+4*q)) (lin3xe0_trail.lateObjs n (21+4*q) a0 t)) /\
 exists cr w,R=lateRear k e0 es w cr rear /\ lin3xv3_num.gapSizeR k w /\ lin3f15_child.rearPrice k cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK k+3))=3.
Local Transparent PK.
Lemma pk_eq k : PK k=2*P0K k+2. Proof. reflexivity. Qed.
Local Opaque PK.
Section Late.
Variables (n z e0:nat) (es:list nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Win : nestW k e0 es (T0 k).
Lemma late_exit_kid : lin3ya5_kstop.trailExitS n (lateKid n e0 es) (21+4*q) (4*PK k+9).
Proof.
 assert (K7:7<=k) by (clear - Kz;lia). unfold lin3ya5_kstop.trailExitS. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold lateKid in TD. cbv zeta in TD. fold k q in TD. set (a0:=lin3f01_enter.trailIndex k (21+4*q)) in *.
 destruct TD as (Eh & Ea & Et & Ev0 & (A4 & X & Ex & Ser) & cr & w & ER & Gs & RP & RN).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold k q in Cnt.
 destruct (lin3ya5_kid.head_turns n z Kz) as (Eu & Eu1 & Qs). fold k q in Eu,Eu1,Qs.
 pose proof (lin3w60_step.uS_four n z Kz) as U4. set (u:=lin3e705_end.turnsLeft (S n) (21+4*q)) in *.
 assert (N:2*h+4<=lin3e137_cnt.cntA (S n) false) by (clear -Cnt Eh;lia).
 destruct (lin3e705_end.turns_spec (S n) (21+4*q) ltac:(clear -Cnt;lia)) as (_ & Tl). fold u in Tl.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 assert (Ub:u<=P0K k) by (clear -Tl Cs;lia). assert (Nb:t<=P0K k) by (clear -Et Qs;lia).
 pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K7;lia))) as Big.
 rewrite Et in Ex. destruct (lin3xw6_chain.nestW_fall k (firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2) e0 es K7 ltac:(clear;lia) Ex Win) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & Gg & Gr & Mb).
 fold q in EB,FB,B0,Rs,L1,Lp1,Lb,Gg,Gr,Mb.
 pose proof (rt_open (route_kid n K7 Ev Lc) Fb h a t v R) as Op. cbv zeta in Op. fold k in Op.
 specialize (Op (fun e=>lin3xs6_z_e714_reserve.margin 18 (lin3e93_sweep.p4 (lin3e223_place.upperP k)) lin3e93_sweep.K1 1 (u*(PK k+3)+(4*PK k+9)+t+1) 3 e) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)
   ltac:(clear -A4 Ea;lia) ltac:(rewrite Eh,Ea;unfold lin3e368_origin.firstIndex,lin3e368_origin.origin in *;clear -X;lia) N).
 unfold route_kid in Op. cbn [rt_land rt_x rt_f rt_w rt_r] in Op. unfold kidLand in Op. cbv zeta in Op. fold k in Op.
 destruct Op as (e & obj & len & Step & Qe & Eq).
 { intros d0 D0.
   assert (D1:lin3xt6_core.phaseX 17 k 0 false (PK k+4) d0) by exact (proj1 (lin3xs6_rel.marginF_low 17 _ _ _ _ _ d0 ltac:(clear;lia)) D0).
   assert (R17:lin3f10_guard.rOK 17) by (unfold lin3f10_guard.rOK;clear;lia). assert (R18:lin3f10_guard.rOK (17+1)) by (unfold lin3f10_guard.rOK;clear;lia).
   assert (Sd:lin3e705_end.tailSeed (S n)=2 \/ lin3e705_end.tailSeed (S n)=1) by (unfold lin3e705_end.tailSeed;rewrite Ev,Lc;clear;lia).
   destruct (lin3ya9_fread.fall_four (length es) 0 17 k false (PK k+4) t (lin3e705_end.tailSeed (S n)+1) u _ (T0 k) b0 bs _ _ w cr (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear) d0
     ltac:(clear;lia) (fun _=>eq_refl) R17 R18 K7 ltac:(clear -Sd;lia) Ser ltac:(clear -Ub Eu1 U4;lia) Nb ltac:(rewrite pk_eq;clear -Big;lia) FB B0 Rs L1 Lp1 Lb Mb Gg Gr Gs RP RN D1)
    as (qx & obj & len & e & St & Qx & Mg & Eqq).
   exists obj,len,e. split;[exact St|]. split.
   - apply (proj2 (lin3xs6_rel.marginF_low 18 _ _ _ _ _ e ltac:(clear;lia))). replace (u*(PK k+3)+(4*PK k+9)+t+1) with qx; [exact Mg|].
     assert (Sd1:lin3e705_end.tailSeed (S n)=1) by (unfold lin3e705_end.tailSeed;rewrite Ev,Lc;reflexivity). rewrite Sd1 in Qx. clear -Qx. lia.
   - rewrite <-Eqq. rewrite <-EB. rewrite ER.
     change (lin3h94_fold.rearRunsO false n h a t v ?R0) with (lin3e706_single.rearRuns n h a t v R0). rewrite Eh,Ea,Ev0. change (22+4*q) with (S (21+4*q)).
     rewrite <-(lin3ya9_plan.late_runs n (21+4*q) a0 t ltac:(clear -Cnt;lia) A4 ltac:(fold u;clear -Eu1 U4;lia)). reflexivity. }
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Qs Et. lia.
Qed.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour.
Hypothesis Lo : (60*(1021*256*1021*lin3e699_pin.measured k q)<13*2^pK k)%Z.
Theorem late_site rear c : lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,lateKid n e0 es rear h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros (_ & Site). assert (K:7<=k) by (clear - Kz;lia). fold k q in Site.
 rewrite Stop in Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n K4) as (E & One).
 set (df:=lin3xv3_lwin.dfOf k (T0 k)). set (mm:=length es).
 pose proof (lin3xw6_chain.chain_len k (e0::es) (PK k) (PK k-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. fold mm in Cl.
 assert (Wf:lin3e92_inv.expOK (firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2) ->
   lin3xw6_chain.headOK k (T0 k) (firstn (S mm) (lin3e17_val.dtsN (PK k))) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es))).
 { intro Ex. destruct (lin3xw6_chain.nestW_fall k (firstIndex false (18+4*lastTurn k)+6) (S (S (3+2*(lastTurn k+2)))+2) e0 es K ltac:(clear;lia) Ex Win) as (b0 & bs & Eb & Fo). fold df in Eb,Fo. rewrite Eb. exact (proj1 Fo). }
 destruct (lin3xw6_site.tail_four_fall mm _ _ _ n q rear c K eq_refl Stop Lo ltac:(fold k;clear -Cl;lia) Wf Site) as (c1 & cr & w & R0 & RP & RN & Gs & End & Ser & A4 & X & Ei & Ex6).
 cbv zeta in End,Ser,A4,X,Ei,Ex6. fold k in End,Ser,A4,X,Ei,Ex6,RP,RN,Gs.
 change (S (S (S (18+4*q)))) with (21+4*q) in End,Ser,A4,X,Ei. set (a0:=lin3f01_enter.trailIndex k (21+4*q)) in *. set (t:=S (S (3+2*(q+2)))) in *.
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room.
 destruct (lin3ya5_kid.head_turns n z Kz) as (Eu & Eu1 & _). fold k q in Eu,Eu1. pose proof (lin3w60_step.uS_four n z Kz) as U4.
 pose proof (lin3ya9_plan.late_ordinary n (21+4*q) a0 t ltac:(clear -Room;lia) A4 ltac:(fold k in Eu1;clear -Eu1 U4;lia) _ _ _ End) as At. fold k in At. change (S (21+4*q)) with (22+4*q) in At.
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (22+4*q) (a0+2) t (L6K k) _ c1 E One ltac:(unfold lin3e368_origin.firstIndex,lin3e368_origin.origin in *;clear -X;fold k;lia) ltac:(clear - Room;lia) At) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R0 P)|].
 do 5 eexists. split;[|exact (conj (N.le_refl _) F)].
 unfold lateKid. cbv zeta. fold k q a0 t. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (conj A4 (conj X (conj Ex6 Ser)))|].
 exists cr,w. split;[reflexivity|exact (conj Gs (conj RP RN))].
Qed.
Hypothesis Pk : (64<=pK k)%Z.
Let hh := hhOf lin3y03_num.Four q.
Let cb := cbOf lin3y03_num.Four (PK k).
Theorem late_free : rootCase k (rootDate k) -> seedGap k -> lin3ya8_z_xs4_kid.KidStop n hh cb.
Proof.
 intros RC Sg. assert (K:7<=k) by (clear -Kz;lia). destruct (lin3ya5_kid.head_turns n z Kz) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia). pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.Four K)|]. exists (fun U0=>lateKid n e0 es (lin3e787_visit.lastRear k U0)). split.
 - unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (late_site _ c (lin3xs4_stop.site_ordinary n U0 c Site)).
 - exact (lin3ya5_kstop.free_of_exit n (lateKid n e0 es) _ _ K (le_n _) Lm RC Sg late_exit_kid U).
Qed.
Theorem late_occ : rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n hh cb.
Proof.
 intros Od Ca Og. assert (K:7<=k) by (clear -Kz;lia). destruct (lin3ya5_kid.head_turns n z Kz) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia). pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.Four K)|]. exists (fun U0=>lateKid n e0 es (lin3x05_site.occRear k U0)). split.
 - unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (late_site _ c (lin3xs4_stop.site_occupied n U0 c Site)).
 - exact (lin3ya5_kstop.occ_of_exit n (lateKid n e0 es) _ _ K (le_n _) Lm Od Ca Og late_exit_kid U).
Qed.
Theorem late_first : rootFirst k (rootDate k) -> lin3ya8_z_xs9_kid.StopAny n hh cb.
Proof.
 intros Fi. assert (K:7<=k) by (clear -Kz;lia). destruct (lin3ya5_kid.head_turns n z Kz) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia). pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.Four K)|]. exists (fun U0=>lateKid n e0 es (lin3e787_visit.lastRear k U0)). split.
 - unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (late_site _ c (lin3xs4_stop.site_ordinary n U0 c Site)).
 - exact (lin3ya5_kstop.first_of_exit n (lateKid n e0 es) _ _ K (le_n _) Lm Fi late_exit_kid U).
Qed.
Theorem late_kid : lin3ya8_z_xu1_kid.StopM n hh cb.
Proof. split;[|split];[exact late_free|exact late_occ|exact late_first]. Qed.
End Late.
