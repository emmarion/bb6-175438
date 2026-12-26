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
(* lin3xt6_kid: THE CHILD (0 mod 4), stop CrossThree with a LEAN head for the WHOLE lean range 15/4 < R <= 5 (new for 60/13 < R <= 5): the one law of lin3xt6_three at route_child.
   three_exit_kid: the pass; site_law_strip / occ_law_strip: pair site to trail (texts of lin3xk0_kid, room in CrossThree's own gap); kid_strip, kid_strip_first, kid_strip_occ: the stop part for free, First (gap or not) and occupied roots.
   The level is a variable.  Nothing here says that the machine never halts. *)
Theorem three_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_read.leanBandX n -> 4<=lin3e705_end.turnsLeft (S n) (20+4*q) ->
 lin3x04_exits.trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 Stop (Gd & Lh & Lr) U4. cbv zeta in Lh,Lr. fold k q in Gd,Lh,Lr. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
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
Theorem site_law_strip n : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_site.threeRoom n q -> lin3x04_site.siteLaw n CrossThree.
Proof.
 intros k q K Four Cs Guard U c Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3xp0_stop.three_site n U c K Cs Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Theorem occ_law_strip n : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_site.threeRoom n q -> lin3x05_child.siteLawO n CrossThree.
Proof.
 intros k q K Four Cs Guard U c Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3xp0_stop.three_siteO n U c K Cs Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
(* the old child theorem of lin3xk0_exit (15/4 < R <= 60/13) with its own type *)
Definition same_kid_exit : ltac:(let T := type of @lin3xk0_exit.three_exit_lean in exact T).
Proof.
 intros n k q K7 K4 Stop (Gd & Lh & Lr) U4. refine (three_exit_kid n K7 K4 Stop _ U4). split;[|exact (conj Lh Lr)].
 cbv zeta in Lh,Lr. unfold lin3xp0_site.threeRoom,lin3v09_site.roomGuard in *. cbv zeta in *. destruct Gd as [Gd|Gd];[left;exact Gd|right].
 refine (lin3v09_site.room_more _ _ _ _ _ _ Gd).
 destruct (lin3xp0_room.room_three n K7 Stop) as (_ & Lg).
 pose proof (lin3xp0_room.gap_huge n K7 Stop) as Hg. cbv zeta in Hg. fold k q in Hg |- *.
 destruct (lin3e707_token.last_gap k ltac:(clear - K7;lia)) as (Br & _). destruct Br as (_ & Br).
 destruct (lin3e707_token.large_scale k ltac:(clear - K7;lia)) as (_ & B1 & B2).
 clear - Hg B1 B2 Br. nia.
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
Hypothesis Wd : lin3xp0_stop.threeWideP k.
Lemma strip_parts : lin3xp0_site.threeRoom n q /\ 4<=lin3e705_end.turnsLeft (S n) (20+4*q) /\ lin3x04_exits.trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 assert (K:7<=k) by (clear -Ek;lia). destruct Wd as (Cs & Ed). fold q in Cs,Ed.
 pose proof (lin3xp0_read.lean_strip n K Cs Ed) as Lb.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20. cbv zeta in U20.
 split;[exact (proj1 Lb)|]. split;[exact U20|exact (three_exit_kid n K K4 Cs Lb U20)].
Qed.
(* free root *)
Theorem kid_strip : rootCase k (rootDate k) -> seedGap k ->
 exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (20+4*q) (3*PK k+8).
Proof.
 intros RC Sg. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) CrossThree).
 split;[exact (site_law_strip n K K4 (proj1 Wd) Gd)|].
 exact (lin3w37_stop.stop_of_mode n CrossThree _ _ (lin3x04_stop.stop_of_exit n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) RC Sg Ex U)).
Qed.
(* First root, no gap asked *)
Theorem kid_strip_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossThree /\ lin3w14_stop.childStopT n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intro Fi. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 split;[exact (site_law_strip n K K4 (proj1 Wd) Gd)|]. exact (lin3w14_stop.stopT_of_exit n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) Fi Ex U).
Qed.
(* occupied root *)
Theorem kid_strip_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n CrossThree /\ lin3x05_child.childStopO n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 split;[exact (occ_law_strip n K K4 (proj1 Wd) Gd)|]. exact (lin3x05_child.stop_of_exitO n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k K Pk) Odd Ca Og Ex U).
Qed.
End Stop.
