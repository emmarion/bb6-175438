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
From L3 Require Import lin3xu6_route lin3xu6_exit lin3xu6_reg.
From L3 Require lin3xs4_stop lin3xs4_kid lin3x04_pass lin3ex4_ostop lin3x04_stop lin3e787_site lin3f02_child.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation CrossFour := lin3e787_stop.CrossFour.
(* lin3xu6_kid: THE CHILD (0 mod 4), CrossTwo and CrossFour with a LEAN trail head, 15/4 < R <= 60/13 (both NEW): the laws of lin3xu6_route at route_kid.
   two_exit_kid ends in KV 0, four_exit_kid in K1 1 (residue 3); then the child's own way down the rows to the root (lin3x04_stop.stop_of_exit, lin3w14_stop.stopT_of_exit, lin3x05_child.stop_of_exitO).
   Parts with the OLD stops' labels hh / cb: free root, First root without the gap, occupied root; KidStop / KidStopO of lin3xs4_kid. *)
Theorem two_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> twoLeanS k -> lin3x04_exits.trailExit n CrossTwo (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Tw. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 destruct (two_exit_route n (route_kid n K7 Ev Lc) rear h a t g R Fb K7 Tw TD) as (Eh & Et & L). fold k q in Eh,Et,L.
 split;[exact Eh|].
 change (kidLand n Fb h a t g R (deadP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) h) t 3) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 assert (W:deadW (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) h) t=lin3e705_end.turnsLeft (S n) h*(PK k+3)+(2*PK k+4)+t+2).
 { unfold deadW,route_kid. cbn [rt_w rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold deadP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XV,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Et. clear - Cs Room2. lia.
Qed.
Theorem four_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> fourLeanS k -> lin3x04_exits.trailExit n CrossFour (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Tw. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 destruct (four_exit_route n (route_kid n K7 Ev Lc) rear h a t g R Fb K7 Tw TD) as (Eh & Et & L). fold k q in Eh,Et,L.
 split;[exact Eh|].
 change (kidLand n Fb h a t g R (wordP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) h) t 3) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 assert (W:wordW (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) h) t=lin3e705_end.turnsLeft (S n) h*(PK k+3)+(4*PK k+9)+t+1).
 { unfold wordW,route_kid. cbn [rt_w rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold wordP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Et. clear - Cs Room2. lia.
Qed.
(* pair site to trail, any rear *)
Lemma kid_site n mode rear c : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 ->
 (forall c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst) ->
 lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,lin3f01_site.tailData n q rear mode h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros k q K Four Law Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (Law c Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Lemma K7k : 7<=k. Proof. clear -Ek. lia. Qed.
Section Mode.
Variables (mode:lin3e787_stop.stopKind) (hh cb:nat).
Hypothesis Ex : lin3x04_exits.trailExit n mode hh cb.
Hypothesis Law : forall rear c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst.
Hypothesis U4 : 4<=lin3e705_end.turnsLeft (S n) hh.
Hypothesis Cb : cb<=4*PK k+9.
Lemma law_free : lin3x04_site.siteLaw n mode.
Proof. intros U c Site. exact (kid_site n mode _ c K7k K4 (Law _) (lin3xs4_stop.site_ordinary n U c Site)). Qed.
Lemma law_occ : lin3x05_child.siteLawO n mode.
Proof. intros U c Site. exact (kid_site n mode _ c K7k K4 (Law _) (lin3xs4_stop.site_occupied n U c Site)). Qed.
Lemma free_stop : rootCase k (rootDate k) -> seedGap k -> exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD hh cb.
Proof.
 intros RC Sg. exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) mode). split;[exact law_free|].
 exact (lin3w37_stop.stop_of_mode n mode _ _ (lin3x04_stop.stop_of_exit n _ _ _ K7k Cb (lin3w23_marker.last_marker k K7k Pk) RC Sg Ex U4)).
Qed.
Lemma first_stop : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n mode /\ lin3w14_stop.childStopT n mode hh cb.
Proof. intro Fi. split;[exact law_free|]. exact (lin3w14_stop.stopT_of_exit n _ _ _ K7k Cb (lin3w23_marker.last_marker k K7k Pk) Fi Ex U4). Qed.
Lemma occ_stop : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n mode /\ lin3x05_child.childStopO n mode hh cb.
Proof. intros Odd Ca Og. split;[exact law_occ|]. exact (lin3x05_child.stop_of_exitO n _ _ _ K7k Cb (lin3w23_marker.last_marker k K7k Pk) Odd Ca Og Ex U4). Qed.
End Mode.
Section Two.
Hypothesis Tw : twoLeanS k.
Lemma two_turns : 4<=lin3e705_end.turnsLeft (S n) (19+4*q).
Proof. exact (lin3x04_stop.turns_any n z (19+4*q) Ek ltac:(fold k q;clear;lia)). Qed.
Lemma two_cb : 2*PK k+4<=4*PK k+9. Proof. clear. lia. Qed.
Theorem kid_two : rootCase k (rootDate k) -> seedGap k -> exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (19+4*q) (2*PK k+4).
Proof. exact (free_stop CrossTwo _ _ (two_exit_kid n K7k K4 Tw) (fun rear c0=>two_site_any n rear c0 K7k Tw) two_turns two_cb). Qed.
Theorem kid_two_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossTwo /\ lin3w14_stop.childStopT n CrossTwo (19+4*q) (2*PK k+4).
Proof. exact (first_stop CrossTwo _ _ (two_exit_kid n K7k K4 Tw) (fun rear c0=>two_site_any n rear c0 K7k Tw) two_turns two_cb). Qed.
Theorem kid_two_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n CrossTwo /\ lin3x05_child.childStopO n CrossTwo (19+4*q) (2*PK k+4).
Proof. exact (occ_stop CrossTwo _ _ (two_exit_kid n K7k K4 Tw) (fun rear c0=>two_site_any n rear c0 K7k Tw) two_turns two_cb). Qed.
Theorem kid_two_part : rootCase k (rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)).
Proof. intros RC Sg. split;[exact (lin3xs4_kid.sizes_of n _ K7k)|exact (kid_two RC Sg)]. Qed.
Theorem kid_two_partO : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3xs4_kid.KidStopO n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)).
Proof. intros Odd Ca Og. destruct (kid_two_occ Odd Ca Og) as (A & B). split;[exact (lin3xs4_kid.sizes_of n _ K7k)|exact (lin3xs4_kid.ostop_of_mode n _ _ _ A B)]. Qed.
End Two.
Section Four.
Hypothesis Tw : fourLeanS k.
Lemma four_turns : 4<=lin3e705_end.turnsLeft (S n) (21+4*q).
Proof. pose proof (lin3w48_c_w24_fold.turns_four3 n z Ek) as U. unfold lin3v16_four.uFour in U. fold k q in U. replace (18+4*q+3) with (21+4*q) in U by (clear;lia). exact U. Qed.
Lemma four_cb : 4*PK k+9<=4*PK k+9. Proof. clear. lia. Qed.
Theorem kid_four : rootCase k (rootDate k) -> seedGap k -> exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (21+4*q) (4*PK k+9).
Proof. exact (free_stop CrossFour _ _ (four_exit_kid n K7k K4 Tw) (fun rear c0=>four_site_any n rear c0 K7k Tw) four_turns four_cb). Qed.
Theorem kid_four_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossFour /\ lin3w14_stop.childStopT n CrossFour (21+4*q) (4*PK k+9).
Proof. exact (first_stop CrossFour _ _ (four_exit_kid n K7k K4 Tw) (fun rear c0=>four_site_any n rear c0 K7k Tw) four_turns four_cb). Qed.
Theorem kid_four_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n CrossFour /\ lin3x05_child.childStopO n CrossFour (21+4*q) (4*PK k+9).
Proof. exact (occ_stop CrossFour _ _ (four_exit_kid n K7k K4 Tw) (fun rear c0=>four_site_any n rear c0 K7k Tw) four_turns four_cb). Qed.
Theorem kid_four_part : rootCase k (rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof. intros RC Sg. split;[exact (lin3xs4_kid.sizes_of n _ K7k)|exact (kid_four RC Sg)]. Qed.
Theorem kid_four_partO : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3xs4_kid.KidStopO n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof. intros Odd Ca Og. destruct (kid_four_occ Odd Ca Og) as (A & B). split;[exact (lin3xs4_kid.sizes_of n _ K7k)|exact (lin3xs4_kid.ostop_of_mode n _ _ _ A B)]. Qed.
End Four.
End Stop.
