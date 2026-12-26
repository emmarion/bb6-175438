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
From L3 Require lin3xt4_gap lin3xu5_head lin3xu5_route lin3xu5_reg lin3xu5_stop lin3xp1_stop lin3x04_pass lin3e709_walk lin3xs4_kid lin3xs4_ostop lin3x04_step.
Local Notation CrossOne := lin3e787_stop.CrossOne.
(* lin3xu5_kid: THE CHILD (0 mod 4), stop CrossOne with a LEAN head (15/4 < R <= 5) by the one law lin3xu5_route.one_route at route_child: head digit 0, the end is KV 0 (even turns) or KE 0 (odd turns), residue 3.
   one_exit_kid: the pass; one_exit_whole: with lin3x04_exits.one_exit the whole mode CrossOne (R <= 5), no premise on the head; the site laws ask no guard (lin3xp1_site.tail_one_any).
   kid_one / kid_one_first / kid_one_occ: the stop part for a free root, a First root without the seed gap, an occupied root.  Level a variable.  Nothing here says that the machine never halts. *)
Theorem one_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3xu5_stop.oneLeanP k -> 4<=lin3e705_end.turnsLeft (S n) (18+4*q) ->
 lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 (Stop & Edge) U4. fold q in Stop,Edge. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 destruct (lin3xu5_reg.one_facts n rear h a t g R K7 Stop Edge TD) as (Eh & _ & Et & HR & L). fold k q in Eh,Et,HR,L.
 specialize (L U4 (route_kid n K7 Ev Lc) Fb).
 change (kidLand n Fb h a t g R (lin3xt4_gap.gapP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q)) t) R) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 split;[exact Eh|]. rewrite <-Eh in Qe,U4.
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 pose proof (lin3f01_site.last_room n K7) as Room2. fold k q in Room2.
 set (u:=lin3e705_end.turnsLeft (S n) h) in *.
 assert (W:lin3xt4_gap.gapW (route_kid n K7 Ev Lc) u t=u*(PK k+3)+(PK k+4)+t-(if lin3e709_walk.lastSide false u then 0 else 1)).
 { unfold lin3xt4_gap.gapW,route_kid. cbn [rt_w rt_x rt_f]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k.
   cbn [lin3xt6_core.offX]. unfold lin3f11_walk.offM,lin3xt4_gap.endS,lin3e709_walk.lastSide. destruct (Nat.even u);cbn [xorb];clear;lia. }
 unfold lin3xt4_gap.gapP in Qe. rewrite W in Qe. cbn [rt_r rt_x rt_f route_kid] in Qe. fold k in Qe.
 exists e,(u*(PK k+3)+(PK k+4)+t-(if lin3e709_walk.lastSide false u then 0 else 1)),3,(if lin3e709_walk.lastSide false u then lin3x04_pass.XV else lin3x04_pass.XE),obj,len.
 split;[exact Step|]. split;[destruct (lin3e709_walk.lastSide false u);exact Qe|]. split;[left;reflexivity|].
 split;[|rewrite Eq,HR;reflexivity].
 rewrite Et. clear - Cs Room2 K7. destruct (lin3e709_walk.lastSide false u);lia.
Qed.
(* the whole mode CrossOne, R <= 5: no premise on the head *)
Theorem one_exit_whole n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossOne -> 4<=lin3e705_end.turnsLeft (S n) (18+4*q) ->
 lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 Stop U4.
 destruct (Z_lt_le_dec (15*lin3e699_pin.measured k q) (4*2^pK k)) as [Ed|Ed].
 - exact (one_exit_kid n K7 K4 (conj Stop Ed) U4).
 - exact (lin3x04_exits.one_exit n K7 K4 Stop (or_intror Ed) U4).
Qed.
Lemma place_child n rear mid : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3f01_site.tailSite n q rear CrossOne mid ->
 exists dst,mid -[tm]->+ dst /\ lin3f02_site.childSite n q rear CrossOne dst.
Proof.
 intros k q K Four (h & a & t & g & R & Data & Pay & End).
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact P|]. exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Theorem site_law_one n : let k:=level n in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k (lastTurn k)=CrossOne -> lin3x04_site.siteLaw n CrossOne.
Proof.
 intros k K Four Cs U c Site. destruct (lin3xp1_stop.one_site n U c K Cs Site) as (mid & Run & Ts).
 destruct (place_child n _ mid K Four Ts) as (dst & P & F). exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|exact F].
Qed.
Theorem occ_law_one n : let k:=level n in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k (lastTurn k)=CrossOne -> lin3x05_child.siteLawO n CrossOne.
Proof.
 intros k K Four Cs U c Site. destruct (lin3xp1_stop.one_siteO n U c K Cs Site) as (mid & Run & Ts).
 destruct (place_child n _ mid K Four Ts) as (dst & P & F). exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|exact F].
Qed.
(* CONTROL: the old child exit of CrossOne (R <= 15/4) as an instance, with its own type *)
Definition same_kid_one : ltac:(let T := type of @lin3x04_exits.one_exit in exact T).
Proof. intros n k q K7 K4 Stop _ U4. exact (one_exit_whole n K7 K4 Stop U4). Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis Cs : lin3e787_stop.chooseStop k q=CrossOne.
Lemma one_parts : 7<=k /\ PK k+4<=4*PK k+9 /\ 4<=lin3e705_end.turnsLeft (S n) (18+4*q) /\ lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3x04_stop.turns_any n z (18+4*q) Ek ltac:(clear;fold k q;lia)) as U18. cbv zeta in U18.
 split;[exact K|]. split;[generalize (PK k);clear;intros;lia|]. split;[exact U18|exact (one_exit_whole n K K4 Cs U18)].
Qed.
(* free root *)
Theorem kid_one : rootCase k (rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n (18+4*q) (PK k+4).
Proof.
 intros RC Sg. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.One K)|].
 exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) CrossOne).
 split;[exact (site_law_one n K K4 Cs)|].
 exact (lin3w37_stop.stop_of_mode n CrossOne _ _ (lin3x04_stop.stop_of_exit n _ _ _ K Cb (lin3w23_marker.last_marker k K Pk) RC Sg Ex U)).
Qed.
(* First root, no gap asked *)
Theorem kid_one_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossOne /\ lin3w14_stop.childStopT n CrossOne (18+4*q) (PK k+4).
Proof.
 intro Fi. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (site_law_one n K K4 Cs)|]. exact (lin3w14_stop.stopT_of_exit n _ _ _ K Cb (lin3w23_marker.last_marker k K Pk) Fi Ex U).
Qed.
(* occupied root *)
Theorem kid_one_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3xs4_kid.KidStopO n (18+4*q) (PK k+4).
Proof.
 intros Odd Ca Og. destruct one_parts as (K & Cb & U & Ex).
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.One K)|].
 exact (lin3xs4_kid.ostop_of_mode n CrossOne _ _ (occ_law_one n K K4 Cs) (lin3x05_child.stop_of_exitO n _ _ _ K Cb (lin3w23_marker.last_marker k K Pk) Odd Ca Og Ex U)).
Qed.
End Stop.
