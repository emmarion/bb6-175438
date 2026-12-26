From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e368_origin lin3e36_res lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e700_space lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e9_unit lin3ex4_head lin3f01_enter lin3f01_guard lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3i22_rear lin3k_phi lin3r_rules lin3v04_band lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w11_rows lin3w14_head lin3w14_stop lin3w23_marker lin3w24_tight lin3w32_cstop lin3w32_cthree lin3w36_dec lin3w37_chain lin3w37_stop lin3w41_head lin3w41_stop lin3w48_c_w12_level lin3w48_c_w14_dec lin3w48_c_w14_facts lin3w48_c_w17_rest lin3w48_c_w17_step lin3w48_c_w24_two lin3w48_c_w36_level lin3w48_c_w36_test lin3w48_c_w37_level lin3w48_c_w39_tight lin3w48_c_w41_level lin3w48_c_w44_tight lin3w48_fast lin3w56_head lin3x04_dec lin3x04_exits lin3x04_heads lin3x04_site lin3x04_step lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_merge lin3x05_site lin3x05_slot lin3x05_stopf lin3x32_frame lin3x52_root lin3y03_gap lin3y03_kid lin3y03_level lin3y03_num.
From L3 Require lin3xk0_exit lin3v21_cthree lin3v21_four lin3v09_site lin3w26_lean lin3xj5_kid lin3xj5_step lin3xh0_reg lin3xh1_reg lin3xh1_contact lin3xh1_root lin3w43_face lin3x05_child lin3x05_site lin3x05_guard lin3f02_last lin3x04_site lin3x04_stop lin3w14_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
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
From L3 Require Import lin3ex4_kid.
From L3 Require lin3xp0_room lin3w23_marker lin3xt6_core lin3xt6_route lin3xt6_three lin3xp0_stop lin3xp0_site lin3xp0_read lin3xk0_exit lin3xk0_kid lin3ex4_ostop.
From L3 Require Import lin3xt6_core lin3xt6_route lin3xt6_three.
Local Notation CrossThree := lin3e787_stop.CrossThree.
From L3 Require lin3xu4_site lin3xu4_route lin3xu4_reg lin3xu4_kstop lin3xu4_kstopo lin3x48_gstop lin3w37_stop lin3ex4_ostop lin3xs4_stop lin3xh4_ssite lin3e96_ind lin3m2_ahalf lin3e105_skel lin3e37_lean lin3h05_origin lin3e108_l1s.
(* lin3xu4_kid: THE CHILD (0 mod 4), stop MergeTwo with the shorter child, the whole band wordTwo, EITHER parity of the last turn, no condition on the root's date mod 4:
   the route law lin3xu4_route.word_route at route_kid.  Free, First and occupied roots. *)
Definition wordTail n : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in
 h=20+4*q /\ a=lin3f01_enter.trailIndex k h /\ t=S (3+2*(q+2)) /\ lin3e707_token.broad k v /\
 exists g rest Rt,R=lin3e20_zone.trailRuns [g] Rt /\ (lin3e93_sweep.p4 (P0K k)<=Z.of_N g<=64*lin3e93_sweep.p4 (upperP k))%Z /\ lin3e105_skel.rN g=0 /\
  lin3b2_rle.den Rt 0inf=lin3m2_ahalf.WOv (2*PK k+3) *> [S0]^^rest *> lin3b2_rle.den (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear) 0inf /\ lin3xh4_ssite.wordPrice k rest.
Theorem word_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3xu4_reg.wordTwo k q -> 4<=lin3e705_end.turnsLeft (S n) (20+4*q) ->
 lin3x48_gstop.trailExitG n (wordTail n) (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 B U4. unfold lin3x48_gstop.trailExitG. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold wordTail in TD. cbv zeta in TD. fold k q in TD. destruct TD as (-> & -> & -> & Bv & g & rest & Rt & -> & Bg & Rg & HR & Wp).
 split;[reflexivity|].
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 pose proof (proj1 (lin3e700_space.room_to_cross n K7)) as L. fold k q in L.
 pose proof (lin3xu4_reg.word_two_stop _ _ B) as Stop.
 assert (Test:lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) lin3e787_stop.MergeTwo) by (rewrite <-Stop;exact (lin3e787_stop.stop_exact k q K7 eq_refl)).
 pose proof (lin3xu4_route.word_route false n (route_kid n K7 Ev Lc) Fb q v g rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];lia).
 rewrite Ej,Ed in T.
 change (S (S (lin3h05_origin.pairsO false q))) with (20+4*q) in T.
 specialize (T L Room2 Test U4 Pay Bv Bg Rg HR Wp).
 change (kidLand n Fb (20+4*q) (lin3f01_enter.trailIndex k (20+4*q)) (S (3+2*(q+2))) v (lin3e20_zone.trailRuns [g] Rt)
   (lin3xu4_route.wordP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (20+4*q)) (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in T.
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 set (u:=lin3e705_end.turnsLeft (S n) (20+4*q)) in *.
 assert (W:lin3xu4_route.wordW (route_kid n K7 Ev Lc) u (S (3+2*(q+2)))=u*(PK k+3)+3*PK k+7+S (3+2*(q+2))+(if Nat.even u then 0 else 1)).
 { unfold lin3xu4_route.wordW,route_kid. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO,lin3e709_walk.lastSide.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. destruct (Nat.even u);cbn [xorb];lia. }
 unfold lin3xu4_route.wordP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Cs Room2. destruct (Nat.even u);lia.
Qed.
Theorem site_law_wordR n rear c : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3xu4_reg.wordTwo k q -> lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,wordTail n rear h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros k q K Four B Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3xu4_site.site_word n rear c K (lin3xu4_reg.word_two_stop _ _ B) (lin3xu4_reg.word_two_deficit k K B) Site) as (v & g & rest & Rt & mid & Run & Pay & Bv & Bg & Rg & HR & At & Wp).
 fold k q in Pay,Bv,Bg,HR,At,Wp.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0.
 assert (Eh:S (S (18+4*q))=20+4*q) by (clear;lia). rewrite Eh in At.
 change (lin3h94_tail.trailIndexO k false (20+4*q)) with (lin3f01_enter.trailIndex k (20+4*q)) in At.
 assert (X:lin3e368_origin.firstIndex false (20+4*q)=lin3e36_res.i0K k+lin3f01_enter.trailIndex k (20+4*q)).
 { unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (20+4*q) _ (S (3+2*(q+2))) v _ mid E One X ltac:(lia) At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold wordTail. cbv zeta. fold k q. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact Bv|].
 exists g,rest,Rt. split;[reflexivity|]. split;[exact Bg|]. split;[exact Rg|]. split;[exact HR|exact Wp].
Qed.
Lemma cb_small n : 3*PK (level n)+8<=4*PK (level n)+9.
Proof. generalize (PK (level n)). intro x. lia. Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis B : lin3xu4_reg.wordTwo k q.
Lemma word_parts : 4<=lin3e705_end.turnsLeft (S n) (20+4*q) /\ lin3x48_gstop.trailExitG n (wordTail n) (20+4*q) (3*PK k+8).
Proof.
 assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20. cbv zeta in U20.
 split;[exact U20|exact (word_exit_kid n K K4 B U20)].
Qed.
(* the site part alone, no condition on the root *)
Theorem kid_word_site : lin3w37_stop.siteLawX n (fun U=>wordTail n (lin3e787_visit.lastRear k U)).
Proof. assert (K:7<=k) by (clear -Ek;lia). unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (site_law_wordR n _ c K K4 B (lin3xs4_stop.site_ordinary n U0 c Site)). Qed.
(* free root *)
Theorem kid_word : rootCase k (rootDate k) -> seedGap k ->
 lin3w37_stop.siteLawX n (fun U=>wordTail n (lin3e787_visit.lastRear k U)) /\ lin3w37_stop.childStopX n (fun U=>wordTail n (lin3e787_visit.lastRear k U)) (20+4*q) (3*PK k+8).
Proof.
 intros RC Sg. assert (K:7<=k) by (clear -Ek;lia). destruct word_parts as (U & Ex).
 split.
 - exact kid_word_site.
 - exact (lin3xu4_kstop.stop_of_exitX n (wordTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) RC Sg Ex U).
Qed.
(* First root, no gap asked: the statement lin3x48's child step takes *)
Theorem kid_word_first : rootFirst k (rootDate k) -> lin3x48_gstop.childStopTG n (wordTail n) (20+4*q) (3*PK k+8).
Proof.
 intro Fi. assert (K:7<=k) by (clear -Ek;lia). destruct word_parts as (U & Ex).
 exact (lin3x48_gstop.stopT_of_exitG n (wordTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) Fi Ex U).
Qed.
(* occupied root *)
Theorem kid_word_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3ex4_ostop.siteLawOX n (fun U=>wordTail n (lin3x05_site.occRear k U)) /\ lin3ex4_ostop.childStopOX n (fun U=>wordTail n (lin3x05_site.occRear k U)) (20+4*q) (3*PK k+8).
Proof.
 intros Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). destruct word_parts as (U & Ex).
 split.
 - unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (site_law_wordR n _ c K K4 B (lin3xs4_stop.site_occupied n U0 c Site)).
 - exact (lin3xu4_kstopo.stop_of_exitOX n (wordTail n) _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) Odd Ca Og Ex U).
Qed.
End Stop.
