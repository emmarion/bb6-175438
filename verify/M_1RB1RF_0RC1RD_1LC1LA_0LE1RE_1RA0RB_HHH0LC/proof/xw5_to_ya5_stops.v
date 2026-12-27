(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e115_to_e362_gate e131_to_f44_vnil e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e232_to_e493_land e246_to_h10_exit e259_to_i38_budget
 e272_to_h69_last e27_to_xv8_fall e308_factor_to_test e33_to_e115_p10 e343_to_e695_law e395_to_e761_measure e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e491_to_e706_join e499_to_e512_hit e56_to_e57_ev e648_to_x93_return
 e674_to_i47_put e687_to_x04_spent e697_to_e698_second e697_to_h22_four e702_to_xs8_enter e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo
 e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold
 e82_to_e456_cap e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor ex1_to_ya1_cond ex4_to_xf1_pass ex4_to_xt6_kid ex4_to_xv5_root ex6u_to_xb1_scan
 ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xw8_marg ex6u_to_xy2_mid ex7_to_xu3_back ex7_to_ya4_car2 exv_to_exv_rows exw_to_xz3_num f02_to_zq_fold
 f11_to_f80_f12_child f14_to_v07_marg f15_to_w59_price f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop h92_to_x75_band h94_to_x28_fser
 i02_to_v14_face i04_to_v06_grow i05_to_w59_pinchs i12_to_w12_guards i42_to_xy3_slot i47_to_v14_pinchs v04_band_to_bsite v06_to_v06_dates
 v14_to_v15_turn v16_foldg_to_modes v16_to_xt6_lser v18_to_w43_level v20_to_xm9_room v20_to_xt6_lnum v21_cthree_to_cthree w14_to_y03_kid
 w22_to_xh1_guard w26_to_xt4_ohead w27_to_xt0_tall w41_to_xt7_root w60_to_xp0_stop w60_to_xu9_line x06_to_xy2_step x07_to_x29_debris x28_to_ya7_exit
 x48_to_xt6_reg xd9_to_xv3_route xe0_to_xw6b_land xi2_to_xt2_prod xm8_to_xu6_exit xp0_to_xt6_three xq3_to_ya4_car3 xt6_to_yb3_reg xu9_to_xw6_site
 xu9_to_ya5_route xv3_to_xw6_stop xv3_to_ya5_walk xw2_to_xy5_num xw5_to_yb1_own xw6c_to_yb3_site.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.

Module lin3xw5_use.
(* what the line owes after its stop, one rest per ending; lin3ya5_stops.line_off turns it into the step (lin3ya1_cond.stepAt). *)
(* What remains after the stop: a step from each of the three endings, or a condition GT on the root and the rows. *)
Import lin3xw5_cover.
Definition lineRests (GT:nat->Prop) (k:nat) : Prop := let N:=k-4 in
 (lin3xs4_line.LinePass N -> lin3ya7_rest.stepFrom N \/ GT k) /\ (lateStop N -> lin3ya7_rest.stepFrom N \/ GT k) /\ (lin3ya7_rest.goneStop N -> lin3ya7_rest.stepFrom N \/ GT k).
End lin3xw5_use.

Module lin3xw6c_stop.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_reg
 lin3xu6_exit.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation onePass := lin3xs4_stop.onePass.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
(* The stop part of CrossFour from R = 75/16 (excluded) to 5, pinch and fold, any rear, any parity of the last turn.
   Exit: KV, turned by the first saved marker to the front FE. *)
Import lin3xu6_reg.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation fourHigh := lin3xw6c_site.fourHigh.
Local Notation uS := lin3w60_step.uS.
Definition olderQ n (RT:Route false n) := lin3xv3_route.olderW RT (uS n) (S (S (3+2*(lastTurn (level n)+2)))).
Theorem four_high_route n z (RT:Route false n) rear src : let m:=S n in let k:=level n in let q:=lastTurn k in
 let h:=S (S (S (S (18+4*q)))) in let a:=lin3h94_tail.trailIndexO k false h in let t:=S (S (3+2*(q+2))) in
 k=z+7 -> rt_x RT=1 -> chooseStop k q=CrossFour -> fourHigh k q -> lin3xs4_stop.siteR n rear src ->
 exists R mid,src -[tm]->+ mid /\ lin3h94_tail.tailAtO false n (lin3e96_ind.Lres m (Fb1R m)) h a t (lin3e37_lean.L6K k) R mid /\
  rt_land RT (Fb1R m) h a t (lin3e37_lean.L6K k) R (lin3xv3_route.olderP RT (uS n) t) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h a t Kz X1 Stop B (_ & Site). assert (K7:7<=k) by (clear -Kz;lia). fold k q in Site. rewrite Stop in Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3xw6c_site.four_dropsA n q rear src (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl Stop B Site)
  as (vs & g & p & rest & Rt & cr & mid & Run & _ & Rear & RP & RN & A4 & X & Ex & P5 & Cap & At).
 cbv zeta in A4,X,Ex,P5,Cap,At. fold k in Rear,RP,RN,A4,X,Ex,P5,Cap,At. change (S (S (S (S (18+4*q))))) with h in A4,X,Ex,P5,Cap,At. fold a in A4,X,Ex,P5,Cap,At. fold t in Ex,P5,Cap,At.
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Cnt. fold k q in Cnt.
 assert (N:2*h+4<=cntA m false) by (clear -Cnt;unfold h,m;lia).
 assert (Pos:(0<2^lin3e83_law.pK k)%Z) by (apply Z.pow_pos_nonneg;unfold lin3e83_law.pK;lia).
 destruct (lin3xv3_cross.cross_series false n h t (lin3e37_lean.L6K k) A4 X N ltac:(unfold t;clear;lia) Ex ltac:(fold k a;clear -P5 Pos;lia) Cap (N.le_refl _)) as (Ser & _ & _).
 cbv zeta in Ser. fold k a m in Ser.
 assert (Eu:lin3h94_tail.turnsLeftO false m h=uS n).
 { unfold uS,lin3e705_gate.tailPairs. fold k q m. change (lin3h94_tail.turnsLeftO false m h) with (turnsLeft m h). f_equal. unfold h. clear. lia. }
 rewrite Eu in Ser.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k m in Cs.
 assert (Sm:2*t+2*uS n<=cntA m false+2).
 { rewrite <-Eu. destruct (lin3h94_tail.turns_specO false m h N) as (_ & L). clear -L X A4 Ex N. unfold a,lin3h94_tail.trailIndexO,lin3e368_origin.pairBase in *. unfold h,t,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 exists (trailRuns (vs++[g]) Rt),mid. split;[exact Run|]. split;[exact At|].
 pose proof (lin3xv3_route.older_route false n RT (Fb1R m) h a t (lin3e37_lean.L6K k) vs g p rest cr Rt (trailRuns (previousGaps k q) rear) X1 A4 X N) as T.
 cbv zeta in T. fold k m in T. rewrite Eu in T.
 exact (T Ser ltac:(clear -Sm Cs U4;lia) ltac:(unfold t in *;clear -Sm Cs U4;lia) (lin3xu9_two.lean_broad k (PeanoNat.Nat.lt_le_incl _ _ K7)) Rear RP RN).
Qed.
Theorem four_high_reading n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> (64<=lin3e83_law.pK k)%Z -> chooseStop k q=CrossFour -> fourHigh k q ->
 olderQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q<=lin3e714_train.limit (upperP k) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (olderQ n RT-1).
Proof.
 intros RG k q Kz P64 Stop B Lim. pose proof RG as [Er Ex Ld]. assert (K7:7<=k) by (clear -Kz;lia).
 unfold lin3xs4_stop.onePass. cbv zeta. fold k q. intros rear c Site.
 destruct (four_high_route n z RT rear c Kz Ex Stop B Site) as (R & src & Run0 & At & L). fold k q in At,L.
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (mid & Run & e & W' & G' & t' & Qe & Rest). clear L.
 set (m:=S n) in *. set (gs:=previousGaps k q) in *. set (w:=olderQ n RT) in *.
 destruct (size_floor n RT M RG) as (P0 & W1 & _ & Tg0). fold m in P0,Tg0.
 destruct (lin3e715_saved.saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K7)) as (Len & Tg). cbv zeta in Len. fold gs in Len,Tg.
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7) P64) as J0. fold q in J0.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (Q64:64<=w).
 { unfold w,olderQ,lin3xv3_route.olderW. fold k m. change (lin3h94_tail.tailSeedO false m) with (tailSeed m). clear -W1 Tg0. unfold PK. lia. }
 assert (Pa:lin3i03_front.passedM (M (Fb1R m)) m false w 3 (trailRuns gs rear) mid).
 { exists e,W',G',t'. split;[|exact Rest]. unfold lin3h96_walk.deadR. change (S m+2) with k. unfold lin3xv3_route.olderP in Qe. fold k m in Qe. rewrite Er in Qe. exact Qe. }
 rewrite <-Len in Lim,J0|-*.
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct gs as [|g0 gs'] eqn:Eg;[cbn [length] in J0;lia|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (lin3i08_root.met_turn _ m w g0 gs' rear mid P0 Tg1 Q64 ltac:(clear -Lim;lia) Pa) as (d1 & R1 & Pa1).
 destruct (lin3i08_root.met_gaps _ m w gs' rear d1 P0 Tg2 Q64 ltac:(clear -Lim;lia) Pa1) as (d2 & R2 & Pa2).
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run0 Run) (evstep_trans _ _ _ _ R1 R2))|].
 replace (w-1+S (length gs')) with (w+length gs') by (clear -Q64;lia). exact Pa2.
Qed.
Section Parts.
Variables (n0 z:nat).
Let n := S n0.
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Stop : chooseStop k q=CrossFour.
Hypothesis B : fourHigh k q.
Theorem four_high_reg RT M : RegRoute n RT M -> sizeP n z (M (Fb1R (S n))) lin3f27_link.FE (olderQ n RT-1) (18+4*q+2) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (olderQ n RT-1).
Proof.
 intros RG Sz. assert (Rm:olderQ n RT-1+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 apply (four_high_reading n z RT M RG Kz P64 Stop B). fold k q. clear -Rm. lia.
Qed.
Theorem four_high_pinch : k mod 4=2 -> StopOK n z (S q).
Proof.
 intro M2. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap. pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 assert (Sz:sizeP n z (mP n) lin3f27_link.FE (olderQ n (route_odd n Ev Two)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold olderQ,lin3xv3_route.olderW,route_odd,lin3h94_tail.tailSeedO. cbn [rt_w rt_f]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q.
   assert (C:(if lin3e709_walk.lastSide true (uS n) then 0 else 1)<=1) by (destruct (lin3e709_walk.lastSide true (uS n));lia).
   revert C. generalize (if lin3e709_walk.lastSide true (uS n) then 0 else 1). intros c C.
   rewrite Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -C Sw Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (four_high_reg _ _ (reg_pinch n Ev Two) Sz)]|exact Sz].
Qed.
Theorem four_high_fold : k mod 4=3 -> StopOK n z (S q).
Proof.
 intro M3. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 assert (Sz:sizeP n z (mF n) lin3f27_link.FE (olderQ n (route_even false n Ev One)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold olderQ,lin3xv3_route.olderW,route_even,lin3h94_tail.tailSeedO. cbn [rt_w rt_f]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite One,Ev. fold k q.
   assert (C:(if lin3e709_walk.lastSide false (uS n) then 0 else 1)<=1) by (destruct (lin3e709_walk.lastSide false (uS n));lia).
   revert C. generalize (if lin3e709_walk.lastSide false (uS n) then 0 else 1). intros c C.
   rewrite Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -C Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (four_high_reg _ _ (reg_fold n Ev One) Sz)]|exact Sz].
Qed.
End Parts.
End lin3xw6c_stop.

Module lin3xx2_rest.
(* leanStop N : the ending of a late line stop at which the climber leans on marker 0 of the root row (latePass and AP < x0 < toll). lean_exit : it is an
   exit of the line like the kept and the spent ending. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3ex6u_base lin3ya0_free lin3ya3_lstop lin3ya7_exit
 lin3ya7_step lin3ya7_roots.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation FE := lin3f27_link.FE.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation QLn n := (lastTurnL (level n)).
Local Notation qeLift := lin3x07_four.qeLift.
Definition leanStop (N:nat) : Prop := latePass N /\ (lin3e9_unit.AP (upn N)<lastValue N<lin3e227_upper.tollL (upn N))%Z.
(* The visit is S QL, where marker 0 was kept. *)
Theorem lean_exit N : 9<=level N -> leanStop N -> lineExit N (S (QLn N)) FE (qeLift N+upn N+3) /\ (valueAt (d0 N) (r0 N) (QLn N) 0<=lin3e9_unit.AP (upn N))%Z.
Proof. intros K9 (LP & B). exact (conj (lin3xx2_exit.exit_lean N K9 LP B) (lin3xw5_facts.kept_at_last (level N) K9)). Qed.
Section WidthS.
Section Checker.

End Checker.
End WidthS.
End lin3xx2_rest.

Module lin3yb2_high.
(* The chain lands for any head token below 75/16 (over lin3xw6b_land.land_top).
   land_any : t = tokJ k i j, 60 Y < 13 a, 16 a < 75 Y, 4j <= i + 4, i <= 4j, a <= 5 Y -> chainF .. (dfOf k t) <> None.   no_edge : 16 a = 75 Y is impossible.
   low_nest : a head token t of the amount w (headTok) with 60 w < 13 a, a <= 5 w and 16 a <= 75 w has its nest of windows; the four head tokens are lin3yb2_cover.head_*. *)
Import lin3e221_loop lin3e83_law lin3yb2_cover.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation pK := lin3e83_law.pK.
Section Token.
Variables (k i j:nat).
Hypothesis K7 : (6<=k)%nat.
Hypothesis J : (2<=j)%nat.
Hypothesis E : lin3e92_inv.expOK i j.
Let a := 2^pK k.
Let x := Z.of_nat (j-2).
Let v := 4*Z.of_nat i-6-8*x.
Let c := 1479*lin3e83_law.cqK k*1021^x.
Let Y := lin3e83_law.Yq k i j.
Lemma Yq_two : Y=c*2^v.
Proof. unfold Y,lin3e83_law.Yq,c,v,x. rewrite lin3e83_law.p2_pow. reflexivity. Qed.
Lemma c_ge : 1<=c.
Proof.
 unfold c,lin3e83_law.cqK,lin3e83_law.uK. assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia).
 assert (1<=1021^x) by (change 1 with (1021^0);apply Z.pow_le_mono_r;unfold x;(clear - x;lia)).
 assert (1<=1479*(87+30*4^Z.of_nat k)) by lia. pose proof (lin3xw6b_core.mle 1 (1479*(87+30*4^Z.of_nat k)) (1021^x) ltac:(lia) H1). clear - H0 H2 x;lia.
Qed.
Lemma df_form : 45*lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j)=24*(16*(a*a*a*a))+150-lin3xw6b_core.DT a (c*2^v) (lin3e83_law.uK k).
Proof.
 pose proof Yq_two as HY. unfold Y in HY.
 set (t:=lin3e83_law.tokJ k i j).
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (lin3e108_end.KR_UKg (lin3e35_kap.PK k) ltac:(unfold lin3e35_kap.PK;lia)) as Kr. fold t in D3.
 set (T3:=lin3e108_end.UKg (lin3e35_kap.PK k)-lin3e92_inv.remT k i j).
 assert (Dt:(t-14)/3=T3) by (replace (t-14) with (T3*3) by (unfold T3;lia);apply Z.div_mul;lia).
 pose proof (lin3w24_room.token_form k i j ltac:(lia)) as Tf. cbv zeta in Tf. fold t in Tf. fold a in Tf.
 destruct (lin3e92_crossz.Yq_form k i j J E) as (z & Ez & _).
 rewrite Ez in Tf. replace (320*lin3e83_law.uK k+103+(5*z+2)) with ((64*lin3e83_law.uK k+21+z)*5) in Tf by ring.
 rewrite Z.div_mul in Tf by lia.
 pose proof (lin3w24_room.six_value k) as Sx. fold a in Sx.
 assert (T3e:T3*3=t-14) by (unfold T3;(clear - D3 Kr t x;lia)).
 unfold lin3xv3_lwin.dfOf. fold t. rewrite Dt. unfold lin3xw6b_core.DT,lin3xw6b_core.lowT.
 rewrite <-HY,Ez. clear - Dt Sx T3 T3e Tf a t;lia.
Qed.
Hypothesis Shape : (4*j<=i+4 /\ i<=4*j)%nat.
Hypothesis Up : a<=5*Y.
Lemma v_three : pK k+4*Z.of_nat k+27<=3*v.
Proof.
 pose proof Up as M. rewrite Yq_two in M.
 assert (X0:0<=x) by (unfold x;lia).
 assert (B1:lin3e83_law.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold lin3e83_law.cqK,lin3e83_law.uK. rewrite Z.pow_add_r by lia. change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   assert (2^6<=2^(2*Z.of_nat k)) by (apply Z.pow_le_mono_r;lia). change (2^5) with 32. change (2^6) with 64 in H. clear - H;lia. }
 assert (B2:1021^x<=2^(10*x)).
 { rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
 assert (P1:0<1021^x) by (apply Z.pow_pos_nonneg;(clear - X0 x;lia)).
 assert (P2:0<lin3e83_law.cqK k) by (unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (V0:8*x+2<=v) by (unfold v,x;lia). assert (V1:v<=8*x+26) by (unfold v,x;lia).
 assert (P3:0<2^v) by (apply Z.pow_pos_nonneg;(clear - J K7 Shape V0 v x;lia)).
 assert (B3:5*(c*2^v)<=2^13*2^(2*Z.of_nat k+5)*2^(10*x)*2^v).
 { unfold c. pose proof (lin3xw6b_core.mle (lin3e83_law.cqK k) (2^(2*Z.of_nat k+5)) (1021^x) ltac:(lia) B1).
   pose proof (lin3xw6b_core.mle (1021^x) (2^(10*x)) (2^(2*Z.of_nat k+5)) ltac:(apply Z.pow_nonneg;lia) B2).
   assert (0<=2^(2*Z.of_nat k+5)*2^(10*x)) by (apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
   assert (5*(1479*lin3e83_law.cqK k*1021^x)<=2^13*2^(2*Z.of_nat k+5)*2^(10*x)) by (change (2^13) with 8192;lia).
   replace (5*(1479*lin3e83_law.cqK k*1021^x*2^v)) with ((5*(1479*lin3e83_law.cqK k*1021^x))*2^v) by ring.
   apply lin3xw6b_core.mle;(clear - H2 P3 v x;lia). }
 rewrite <-!Z.pow_add_r in B3 by (clear - J K7 Shape V0 V1 v x;lia).
 assert (H:2^pK k<=2^(13+(2*Z.of_nat k+5)+10*x+v)) by (unfold a in M;(clear - B3 J K7 M Shape V0 V1 c v x;lia)).
 apply Z.pow_le_mono_r_iff in H;[|(clear;lia)|(clear - K7 V0 V1 v x;lia)].
 pose proof (lin3e92_crossz.pK_big k ltac:(clear - K7;lia)). lia.
Qed.
Theorem land_any : 60*Y<13*a -> 16*a<75*Y ->
 lin3xw6_chain.chainF k (lin3e35_kap.PK k) (lin3e35_kap.PK k) (lin3e35_kap.PK k-1) (lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j))<>None.
Proof.
 intros H1 Hi. pose proof v_three as V3. rewrite Yq_two in H1,Hi.
 apply (lin3xw6b_land.land_top k K7 v c (lin3xv3_lwin.dfOf k (lin3e83_law.tokJ k i j)));[unfold v,x;(clear - J Shape v x;lia)|exact c_ge|fold a;(clear - H1 J Shape a c v x;lia)|exact Hi|exact V3|exact df_form].
Qed.
End Token.
Lemma no_edge k y : 16*2^pK k<>75*y.
Proof. replace (75*y) with (3*(25*y)) by ring. apply lin3xw6b_core.no_three. unfold pK. lia. Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Local Notation PKK k := (lin3e35_kap.PK k).
(* A head token of the amount w. *)
Definition headTok (k:nat) (w t:Z) : Prop := exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq k i j=w /\ tokJ k i j=t.
Theorem low_nest k w t : 6<=k -> headTok k w t -> (60*w<13*2^pK k /\ 2^pK k<=5*w)%Z -> (16*2^pK k<=75*w)%Z -> exists e0 es,lin3xw6_chain.nestW k e0 es t.
Proof.
 intros K (i & j & J & E & Sh & <- & <-) (H1 & H2) Hi. pose proof (no_edge k (Yq k i j)) as Ne.
 pose proof (land_any k i j K J E Sh H2 H1 ltac:(clear -Hi Ne;lia)) as L.
 destruct (lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k (tokJ k i j))) as [es|] eqn:F;[|destruct (L eq_refl)].
 destruct (lin3xw6_chain.chainF_cons _ _ _ _ _ _ F) as (e0 & es' & ->). exists e0,es'. exact (lin3xw6_chain.chainF_ok _ _ _ _ _ _ F).
Qed.
End lin3yb2_high.

Module lin3yb2_kid.
(* Late and nested late CrossTwo on the child route (k = 0 mod 4), any depth, below 60/13: lin3yb2_route.late_land at route_kid, the site lin3yb2_route.two_pair, the three ends of lin3ya5_kstop.
   kid_parts : any trail relation with an exit (trailExitS) and a site law gives the three parts of StopM (free, occupied, First): the stop is an argument.
   Size stated as stop Two: head 19+4q, 2*PK+4.  Exit KV (XV).  StopM says nothing at a missing root: read it with a root. *)
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3ya0_z_ex4_kid
 lin3xt6_core lin3xt6_route lin3xt6_three lin3xu9_kid.
Local Notation pK := lin3e83_law.pK.
Local Notation uS := lin3w60_step.uS.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Local Notation T0 k := (lin3e83_law.tokJ k (20+8*(lastTurn k+2)+2) (S (3+2*(lastTurn k+2))+2)).
Local Notation nestW := lin3xw6_chain.nestW.
Local Notation siteLaw n TD := (forall rear c,lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->+ dst /\ exists h a t g R,TD rear h a t g R /\ (lin3e37_lean.L6K (level n)<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG (level n) g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst).
Theorem kid_parts n (TD:lin3x48_gstop.tdT) st : let k:=level n in let q:=lastTurn k in 7<=k -> (64<=pK k)%Z -> cbOf st (PK k)<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) (hhOf st q) ->
 lin3ya5_kstop.trailExitS n TD (hhOf st q) (cbOf st (PK k)) -> siteLaw n TD -> lin3xu1_kid.StopM n (hhOf st q) (cbOf st (PK k)).
Proof.
 intros k q K Pk Cb U Ex Law. pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm. pose proof (lin3xs4_kid.sizes_of n st K) as Sz. fold k q in Sz.
 split;[|split].
 - intros RC Sg. split;[exact Sz|]. exists (fun U0=>TD (lin3e787_visit.lastRear k U0)). split.
   + unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (Law _ c (lin3xs4_stop.site_ordinary n U0 c Site)).
   + exact (lin3ya5_kstop.free_of_exit n TD _ _ K Cb Lm RC Sg Ex U).
 - intros Od Ca Og. split;[exact Sz|]. exists (fun U0=>TD (lin3x05_site.occRear k U0)). split.
   + unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (Law _ c (lin3xs4_stop.site_occupied n U0 c Site)).
   + exact (lin3ya5_kstop.occ_of_exit n TD _ _ K Cb Lm Od Ca Og Ex U).
 - intro Fi. split;[exact Sz|]. exists (fun U0=>TD (lin3e787_visit.lastRear k U0)). split.
   + unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (Law _ c (lin3xs4_stop.site_ordinary n U0 c Site)).
   + exact (lin3ya5_kstop.first_of_exit n TD _ _ K Cb Lm Fi Ex U).
Qed.
Definition twoKid n e0 es : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in let a0:=lin3h94_tail.trailIndexO k false (19+4*q) in
 h=20+4*q /\ a=a0+2 /\ t=S (3+2*(q+2)) /\ v=lin3e37_lean.L6K k /\
 (4<=a0 /\ lin3e368_origin.firstIndex false (19+4*q)=lin3e36_res.i0K k+a0 /\ 2*(20+4*q)+4<=lin3e137_cnt.cntA (S n) false /\
  lin3xe0_trail.seriesL k t (lin3h94_tail.tailSeedO false (S n)+1) (lin3h94_tail.turnsLeftO false (S n) (19+4*q)) (lin3e108_l1s.trlO k (lin3e36_res.i0K k+(a0+2-2)) t (lin3e37_lean.L6K k) [] (lin3h94_fold.finalPlanO false n (20+4*q)))) /\
 exists w,R=lin3yb2_route.lateRearT k (T0 k) e0 es w (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear) /\ lin3xv3_num.gapSizeR k w.
Section Late.
Variables (n z e0:nat) (es:list nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Win : nestW k e0 es (T0 k).
Lemma turns_up : lin3e705_end.turnsLeft (S n) (19+4*q)=uS n+3.
Proof.
 pose proof (lin3f01_site.last_room n ltac:(fold k;clear -Kz;lia)) as Rm. fold k q in Rm. unfold uS,lin3e705_gate.tailPairs. fold k q.
 destruct (lin3e705_end.turns_spec (S n) (19+4*q) ltac:(clear -Rm;lia)) as (_ & L1). destruct (lin3e705_end.turns_spec (S n) (18+4*S q) ltac:(clear -Rm;lia)) as (_ & L2). clear -L1 L2. lia.
Qed.
Theorem two_exit_kid : lin3ya5_kstop.trailExitS n (twoKid n e0 es) (19+4*q) (2*PK k+4).
Proof.
 assert (K7:7<=k) by (clear - Kz;lia). unfold lin3ya5_kstop.trailExitS. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold twoKid in TD. cbv zeta in TD. fold k q in TD. set (a0:=lin3h94_tail.trailIndexO k false (19+4*q)) in *.
 destruct TD as (-> & -> & -> & -> & (A4 & X & N & Ser) & w & -> & Gs).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3w60_step.uS_four n z Kz) as U4. destruct (lin3ya5_kid.head_turns n z Kz) as (_ & _ & Qs). fold k q in Qs.
 destruct (lin3yb2_reg.two_meter k (PeanoNat.Nat.lt_le_incl _ _ K7)) as (Ex & _). fold q in Ex.
 pose proof turns_up as Tu. pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 destruct (lin3e705_end.turns_spec (S n) (19+4*q) ltac:(clear -N;lia)) as (_ & Tl).
 assert (Ub:4<=lin3h94_tail.turnsLeftO false (S n) (19+4*q)<=P0K k).
 { change (lin3h94_tail.turnsLeftO false (S n) (19+4*q)) with (lin3e705_end.turnsLeft (S n) (19+4*q)). split;[rewrite Tu;clear -U4;lia|clear -Tl Cs;lia]. }
 pose proof (lin3yb2_route.late_land false n (route_kid n K7 Ev Lc) Fb (19+4*q) a0 (S (3+2*(q+2))) (20+8*(q+2)+2) (S (3+2*(q+2))+2) e0 es w (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)
   (PeanoNat.Nat.lt_le_incl _ _ K7) A4 X N ltac:(clear;lia) Ex Win Ser Ub ltac:(fold k;clear -Qs;lia) Gs) as T. fold k in T.
 change (kidLand n Fb (20+4*q) (a0+2) (S (3+2*(q+2))) (lin3e37_lean.L6K k) (lin3yb2_route.lateRearT k (T0 k) e0 es w (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear))
   (lin3yb2_route.lateP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (19+4*q)) (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in T.
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq). set (u:=lin3e705_end.turnsLeft (S n) (19+4*q)) in *.
 assert (W:lin3yb2_route.lateW (route_kid n K7 Ev Lc) u (S (3+2*(q+2)))=u*(PK k+3)+2*PK k+2*q+14).
 { unfold lin3yb2_route.lateW,route_kid. cbn [rt_w rt_f rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold lin3yb2_route.lateP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XV,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Qs. lia.
Qed.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo.
Hypothesis Lo : (60*(1021*lin3e699_pin.measured k q)<13*2^pK k)%Z.
Theorem two_site : siteLaw n (twoKid n e0 es).
Proof.
 intros rear c (Test & Site). assert (K:7<=k) by (clear - Kz;lia). fold k q in Test,Site. rewrite Stop in Test,Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3yb2_reg.two_meter k (PeanoNat.Nat.lt_le_incl _ _ K)) as (_ & Y). fold q in Y.
 destruct (lin3yb2_route.two_pair n q rear e0 es c (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl Test ltac:(fold k;rewrite Y;exact Lo) Win Site) as (mid & w & Run & Gs & At & Ser & A4 & X & N & _).
 fold k in Run,Gs,At,Ser,A4,X,N. set (a0:=lin3h94_tail.trailIndexO k false (19+4*q)) in *. change (S (19+4*q)) with (20+4*q) in At,Ser,N.
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (20+4*q) (a0+2) (S (3+2*(q+2))) _ _ mid E One ltac:(unfold lin3e368_origin.firstIndex,lin3e368_origin.origin in *;clear -X;fold k;lia) N At) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj (N.le_refl _) F)].
 unfold twoKid. cbv zeta. fold k q a0. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (conj A4 (conj X (conj N Ser)))|]. exists w. exact (conj eq_refl Gs).
Qed.
Hypothesis Pk : (64<=pK k)%Z.
Theorem two_kid : lin3xu1_kid.StopM n (hhOf lin3y03_num.Two q) (cbOf lin3y03_num.Two (PK k)).
Proof.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 apply (kid_parts n (twoKid n e0 es) lin3y03_num.Two);[fold k;clear -Kz;lia|exact Pk|cbn [lin3y03_kid.cbOf];fold k;clear;lia|cbn [lin3y03_kid.hhOf];fold k q;rewrite turns_up;clear -U4;lia|exact two_exit_kid|exact two_site].
Qed.
(* The rear form that the child's stop asks for (lin3ya4_rear0.RearStop). *)
Theorem two_rear : lin3ya4_rear0.RearStop n (19+4*q) (2*PK k+4).
Proof.
 pose proof (lin3w60_step.uS_four n z Kz) as U4. assert (K:7<=k) by (clear -Kz;lia).
 apply (lin3ya4_rear4.rear_exitS n z Kz Pk (twoKid n e0 es) (19+4*q) (2*PK k+4) (lin3xs4_kid.sizes_of n lin3y03_num.Two K) ltac:(fold k;clear;lia) ltac:(fold k q;rewrite turns_up;clear -U4;lia) two_exit_kid two_site).
Qed.
End Late.
End lin3yb2_kid.

Module lin3yb3_kid.
(* The upper band 75/16 < R <= 5 on the child route (k = 0 mod 4), both stops: the parts of StopM and the rear form of the short occupied root.
   twoTailR    : CrossTwo behind the cascade, the word with the weak price;  two_exitH its exit XK (size stated as stop Three: 20+4q, 3*PK+8, as lin3xu9_kid.dropTail);  two_siteH the site.
   four_siteH  : lin3ya9_kid.crossKid from the site in the band (lin3xw6c_site.four_dropsA); its exit lin3ya9_kid.cross_exit_kid has no band.
   two_kidH, four_kidH : StopM (free, occupied, First);  two_rearH, four_rearH : lin3ya4_rear0.RearStop. *)
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3ya0_z_ex4_kid
 lin3xt6_core lin3xt6_route lin3xt6_three lin3xu9_kid.
Local Notation pK := lin3e83_law.pK.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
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
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 subst h v R.
 pose proof (lin3yb3_route.drops_landR false n (route_kid n K7 Ev Lc) Fb (20+4*q) a t vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear) Ea (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(rewrite Et;clear;lia) U4 Fa Rear) as T.
 cbv zeta in T. fold k in T.
 change (kidLand n Fb (20+4*q) a t (lin3e37_lean.L6K k) (lin3e20_zone.trailRuns (vs++[g]) Rt)
   (lin3xu9_route.dropsP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (20+4*q)) t) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in T.
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 set (u:=lin3e705_end.turnsLeft (S n) (20+4*q)) in *.
 assert (W:lin3xu9_route.dropsW (route_kid n K7 Ev Lc) u t=u*(PK k+3)+3*PK k+7+t+(if Nat.even u then 0 else 1)).
 { unfold lin3xu9_route.dropsW,route_kid. cbn [rt_w rt_f]. unfold lin3h94_tail.tailSeedO,lin3e709_walk.lastSide.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. destruct (Nat.even u);cbn [xorb];lia. }
 unfold lin3xu9_route.dropsP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Et. clear - Cs Room2. destruct (Nat.even u);lia.
Qed.
Theorem two_siteH n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3yb3_reg.twoHigh k q -> siteLaw n (twoTailR n).
Proof.
 intros k q Kz K4 Stop (B1 & _) rear c (Test & Site). cbv zeta in B1. assert (K:7<=k) by (clear - Kz;lia). fold k q in Test,Site. rewrite Stop in Test,Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3yb2_reg.two_meter k (PeanoNat.Nat.lt_le_incl _ _ K)) as (_ & Y). fold q in Y.
 destruct (lin3yb3_site.two_pairH n q rear c (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl Test ltac:(fold k;rewrite Y;exact B1) Site) as (vs & g & p & rest & Rt & mid & Run & Rear & A4 & X & N & _ & Ex & P5 & Cap & At).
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
 destruct (lin3xw6c_site.four_dropsA n q rear c (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl Stop B Site) as (vs & g & p & rest & Rt & G0 & mid & Run & _ & Rear & RP & RN & A4 & X & Ex & P5 & Cap & At).
 fold k in Rear,RP,RN,A4,X,Ex,P5,Cap,At.
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room.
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
Theorem two_kidH : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3yb3_reg.twoHigh k q -> lin3xu1_kid.StopM n (hhOf lin3y03_num.Three q) (cbOf lin3y03_num.Three (PK k)).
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
Theorem four_kidH : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> lin3xw6c_site.fourHigh k q -> lin3xu1_kid.StopM n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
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
End lin3yb3_kid.

Module lin3yb3_line.
(* The upper band 75/16 < R <= 5 on the line, both stops: LinePass.
   line_two_highF  : CrossTwo, front F1, size lin3xh4_pass.qeShort2 (as lin3xu9_line.pass_dropF);  line_four_highF : CrossFour, front FV (lin3yb3_site.four_dropsH). *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt lin3h92_meter lin3e27_geo
 lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3w11_tests
 lin3y01g_num lin3xu9_line.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Definition highL (k:nat) (w:Z) : Prop := (75*w<16*2^pK k /\ 2^pK k<=5*w)%Z.
Section Line.
Variable n:nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (countO true QL)))).
Hypothesis K9 : 9<=ka.
Hypothesis Irr : ka mod 4=1.
Hypothesis FD : first_dateO true ka<=QL.
Section Two.
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossTwo.
Hypothesis Band2 : highL ka (1021*measuredL ka QL).
Theorem line_two_highF : lin3x07_site.passF n (wid n) lin3f27_link.F1 (lin3xh4_pass.qeShort2 n).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia). destruct Band2 as (B1 & _).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 destruct (lin3yb2_line.line_two_meter n K9 Irr FD) as (_ & Y).
 destruct (lin3yb3_site.two_lineH true n FbN QL Rr c (PeanoNat.Nat.lt_le_incl _ _ K) (conj FD (conj Count (conj Room2 Fit))) Test ltac:(rewrite Y;exact B1) Bs)
   as (vs & g & p & rest & Rt & mid & Run & Rear & A4 & X & N0 & _ & Ex & P5 & Cap & At).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 pose proof (lin3yb3_route.drops_landR true n (lin3xt6_route.route_even true n Ev Lc) FbN hh _ (S dd) vs g p rest Rt Rr eq_refl (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(unfold lin3e227_relay.twoExtra;clear;lia) U2 (conj A4 (conj X (conj N0 (conj Ex (conj P5 Cap))))) Rear) as T.
 destruct (T mid At) as (dst & Run2 & Md).
 unfold lin3xu9_route.dropsP in Md. rewrite lin3xu9_line.drop_sizeL in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r. exact Md.
Qed.
Theorem line_two_highP : lin3xs4_line.LinePass n.
Proof. do 2 eexists. split;[exact line_two_highF|exact (lin3xh4_pass.size_short2 n)]. Qed.
End Two.
Section Four.
Local Notation hh := (S (S (S (S kk)))).
Local Notation tt := (S (S dd)).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) hh).
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossFour.
Hypothesis Band4 : highL ka (266864896*measuredL ka QL).
Theorem line_four_highF : lin3x07_site.passF n (wid n) lin3f27_link.FV (lin3x07_short.qeShort n+(if lin3e709_walk.lastSide false u4 then 0 else 1)).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia). destruct Band4 as (B1 & B2). cbv zeta in B1,B2. rewrite <-(lin3ya9_lpass.line_six n K9 Irr FD) in B1,B2.
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & _).
 destruct (lin3yb3_site.four_dropsH true n FbN QL Rr c K (lin3ya9_lpass.line_prepared n K9 Irr FD) Test B1 B2 Bs)
  as (vs & g & p & rest & Rt & cr & mid & Run & Rear & RP & RN & A4 & X & N & Ei & Ex & Cap & At).
 rewrite <-Ei in B2.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (lin3xv3_cross.cross_series true n hh tt (lin3e37_lean.L6K ka) A4 X N ltac:(unfold lin3e227_relay.twoExtra;clear;lia) Ex ltac:(clear - B2 Pos;lia) Cap (N.le_refl _)) as (Ser & _ & _).
 cbv zeta in Ser.
 pose proof (lin3h96_series.count_smallO true n) as Cs. pose proof (lin3x07_four.turns_four n Irr K9) as U4.
 assert (Sm:2*tt+2*u4<=cntA (S n) true+2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N) as (_ & L). clear - L X A4 Room2. unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e227_relay.twoExtra,pairsO,countO,lin3e368_origin.firstIndex in *. cbn [lin3e368_origin.origin] in *. lia. }
 pose proof (lin3xv3_route.older_route true n (lin3xt6_route.route_even true n Ev Lc) FbN hh _ tt (lin3e37_lean.L6K ka) vs g p rest cr Rt Rr eq_refl A4 X N) as T.
 cbv zeta in T. specialize (T Ser ltac:(clear - Sm Cs U4;lia) ltac:(clear - Sm Cs U4;lia) (lin3xu9_two.lean_broad ka (PeanoNat.Nat.lt_le_incl _ _ K)) Rear RP RN).
 destruct (T mid At) as (dst & Run2 & Md).
 exists dst,3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 unfold lin3x03_tape.enteredF. refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ Md). intros e He.
 unfold lin3xv3_route.olderP in He. rewrite (lin3ya9_lpass.drop_size n K9 Irr Ev Lc) in He. 
 replace (lin3x07_short.qeShort n+(if lin3e709_walk.lastSide false u4 then 0 else 1)+lin3x03_tape.slack lin3f27_link.FV) with (S (lin3x07_short.qeShort n)+(if lin3e709_walk.lastSide false u4 then 0 else 1)) by (cbn [lin3x03_tape.slack];clear;lia).
 exact He.
Qed.
Theorem line_four_highP : lin3xs4_line.LinePass n.
Proof.
 do 2 eexists. split;[exact line_four_highF|]. destruct (lin3e709_walk.lastSide false u4);clear;lia.
Qed.
End Four.
End Line.
End lin3yb3_line.

Module lin3yb3_cover.
(* CrossTwo and CrossFour stop on their whole band, on every route (laws; the covers are lin3ya5_stops).  A = 2^pK k, w = 1021 y (CrossTwo), 1021*256*1021 y (CrossFour), y = measured or measuredL of the last turn.
   crossBand k w : 60 w < 13 A, A <= 5 w (60/13 < R <= 5). It is cut at 75/16: below, the late law with lin3yb2_high.low_nest; above, the cascade of the files lin3yb3_*; 16 A = 75 w is impossible (lin3yb2_high.no_edge).
   two_regA, two_kidA, two_lineA;  four_regA, four_kidA, four_lineA : crossBand -> the stop (StopOK; StopM and RearStop together; LinePass).
   StopM and RearStop say nothing without the root they are read at.  Exact integers, no test, no number width, no level cap. *)
Import lin3e221_loop lin3e83_law lin3h92_meter lin3xv1_cover lin3xw5_cover.
Local Notation pK := lin3e83_law.pK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation StopM := lin3xu1_kid.StopM.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Notation LinePass := lin3xs4_line.LinePass.
Local Notation xx k := (1021*measured k (lastTurn k))%Z.
Local Notation ww k := (1021*256*1021*measured k (lastTurn k))%Z.
Local Notation xl k := (1021*measuredL k (lastTurnL k))%Z.
Local Notation wl k := (266864896*measuredL k (lastTurnL k))%Z.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK Yq lin3e35_kap.P0K lastTurnL measuredL.
Definition crossBand (k:nat) (w:Z) : Prop := (60*w<13*2^pK k /\ 2^pK k<=5*w)%Z.
Lemma band_cut k y : crossBand k y -> (16*2^pK k<=75*y)%Z \/ (75*y<16*2^pK k /\ 2^pK k<=5*y)%Z.
Proof.
 intros (H1 & H2). destruct (Z_lt_le_dec (75*y) (16*2^pK k)) as [L|L];[right;exact (conj L H2)|left;exact L].
Qed.
Lemma band_two k : crossBand k (xx k) -> lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossTwo.
Proof.
 intros (H1 & H2). pose proof (pow_pos k) as A0. unfold lin3e787_stop.chooseStop. cbv zeta. revert H1 H2 A0. generalize (measured k (lastTurn k)) (2^pK k)%Z. clear. intros y a H1 H2 A0.
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[reflexivity|lia] end.
Qed.
Lemma band_four k : crossBand k (ww k) -> lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour.
Proof.
 intros (H1 & H2). pose proof (pow_pos k) as A0. unfold lin3e787_stop.chooseStop. cbv zeta. revert H1 H2 A0. generalize (measured k (lastTurn k)) (2^pK k)%Z. clear. intros y a H1 H2 A0.
 do 4 (match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end).
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[reflexivity|lia] end.
Qed.
(* Pinch and fold *)
Section Reg.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Theorem two_regA : crossBand k (xx k) -> lin3xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intro B. pose proof (band_two k B) as St. assert (K:7<=k) by (clear -Kz;lia). destruct (band_cut k _ B) as [L|H].
 - destruct (lin3yb2_high.low_nest k _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (lin3yb2_cover.head_two k (PeanoNat.Nat.lt_le_incl _ _ K)) B L) as (e0 & es & W).
   destruct Rt as [M|M];[exact (lin3yb2_reg.two_pinch n0 z e0 es Kz Z1 P64 St (proj1 B) W M)|exact (lin3yb2_reg.two_fold n0 z e0 es Kz Z1 P64 St (proj1 B) W M)].
 - destruct Rt as [M|M];[exact (lin3yb3_reg.two_high_pinch n0 z Kz Z1 M St H)|exact (lin3yb3_reg.two_high_fold n0 z Kz Z1 M St H)].
Qed.
Theorem four_regA : crossBand k (ww k) -> lin3xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intro B. pose proof (band_four k B) as St. apply lin3ya5_side.stop_new. assert (K:7<=k) by (clear -Kz;lia). destruct (band_cut k _ B) as [L|H].
 - destruct (lin3yb2_high.low_nest k _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (lin3yb2_cover.head_four k (PeanoNat.Nat.lt_le_incl _ _ K)) B L) as (e0 & es & W).
   destruct Rt as [M|M];[exact (lin3xw6_stop.chain_pinch n0 z e0 es Kz Z1 St (proj1 B) W M)|exact (lin3xw6_stop.chain_fold n0 z e0 es Kz Z1 St (proj1 B) W M)].
 - destruct Rt as [M|M];[exact (lin3xw6c_stop.four_high_pinch n0 z Kz Z1 P64 St H M)|exact (lin3xw6c_stop.four_high_fold n0 z Kz Z1 P64 St H M)].
Qed.
End Reg.
(* The child *)
Section Kid.
Variables (n z:nat).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis P64 : (64<=pK k)%Z.
Definition KidBoth : Prop := exists hh cb,StopM n hh cb /\ RearStop n hh cb.
Theorem two_kidA : crossBand k (xx k) -> KidBoth.
Proof.
 intro B. pose proof (band_two k B) as St. assert (K:7<=k) by (clear -Kz;lia). destruct (band_cut k _ B) as [L|H].
 - destruct (lin3yb2_high.low_nest k _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (lin3yb2_cover.head_two k (PeanoNat.Nat.lt_le_incl _ _ K)) B L) as (e0 & es & W). do 2 eexists. split;[exact (lin3yb2_kid.two_kid n z e0 es Kz K4 W St (proj1 B) P64)|exact (lin3yb2_kid.two_rear n z e0 es Kz K4 W St (proj1 B) P64)].
 - do 2 eexists. split;[exact (lin3yb3_kid.two_kidH n z Kz K4 P64 St H)|exact (lin3yb3_kid.two_rearH n z Kz K4 P64 St H)].
Qed.
Theorem four_kidA : crossBand k (ww k) -> KidBoth.
Proof.
 intro B. pose proof (band_four k B) as St. assert (K:7<=k) by (clear -Kz;lia). destruct (band_cut k _ B) as [L|H].
 - destruct (lin3yb2_high.low_nest k _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (lin3yb2_cover.head_four k (PeanoNat.Nat.lt_le_incl _ _ K)) B L) as (e0 & es & W). do 2 eexists. split;[exact (lin3ya9_lkid.late_kid n z e0 es Kz K4 W St (proj1 B) P64)|].
   exact (lin3ya4_rear4.rear_exitS n z Kz P64 (lin3ya9_lkid.lateKid n e0 es) _ _ (lin3xs4_kid.sizes_of n lin3y03_num.Four K) (le_n _) (lin3xu6_kid.four_turns n z Kz) (lin3ya9_lkid.late_exit_kid n z e0 es Kz K4 W)
     (fun rear c Site=>lin3ya9_lkid.late_site n z e0 es Kz K4 W St (proj1 B) rear c Site)).
 - do 2 eexists. split;[exact (lin3yb3_kid.four_kidH n z Kz K4 P64 St H)|exact (lin3yb3_kid.four_rearH n z Kz K4 P64 St H)].
Qed.
Lemma both_m : KidBoth -> exists hh cb,StopM n hh cb.                              Proof. intros (h & c & H & _). exists h,c. exact H. Qed.
Lemma both_r : KidBoth -> exists hh cb,RearStop n hh cb.                           Proof. intros (h & c & _ & H). exists h,c. exact H. Qed.
End Kid.
(* The line *)
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Local Notation LSpec := (lin3e787_stop.stopSpec k (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k)))))).
Lemma two_specB : crossBand k (xl k) -> LSpec lin3e787_stop.CrossTwo.
Proof.
 intros (H1 & H2). pose proof (YP N K9) as P. pose proof (lin3v20_tail4.large_line true N _ (FD N K9)) as Lg.
 set (i:=lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) in *. set (t:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k))))) in *.
 assert (Ei:i=17+8*(lastTurnL k+2)) by (unfold i,lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];clear;lia).
 assert (Et:t=2+2*(lastTurnL k+2)) by (unfold t,lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];clear;lia).
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K9;lia) Lg) as (B1 & _).
 assert (U:lin3e308_gate.amount k i t=measuredL k (lastTurnL k)) by (rewrite Ei,Et;exact (meter_formulaL k (lastTurnL k+2))).
 cbv beta iota zeta delta [lin3e787_stop.stopSpec].
 rewrite (lin3e787_stop.crossing_amount k i t) by (try (clear - K9;lia);apply Vd;clear;lia). rewrite (lin3e787_stop.crossing_amount k (i+2) (S t)) by (try (clear - K9;lia);apply Vd;clear;lia).
 rewrite B1,U. pose proof (pow_pos k) as A0. clear -H1 H2 P A0. generalize dependent (2^pK k)%Z. intros. lia.
Qed.
Lemma four_specB : crossBand k (wl k) -> LSpec lin3e787_stop.CrossFour.
Proof.
 intros (B1 & B2). refine (lin3xj2_pass.four_spec N ltac:(clear - K9;lia) (FD N K9) (YP N K9) _ _);pose proof (YP N K9) as P;revert P B1 B2;generalize (measuredL k (lastTurnL k)) (2^pK k)%Z;clear;intros;lia.
Qed.
Theorem two_lineA : crossBand k (xl k) -> LinePass N.
Proof.
 intro B. pose proof (two_specB B) as St. destruct (band_cut k _ B) as [L|H].
 - destruct (lin3yb2_high.low_nest k _ _ (PeanoNat.Nat.lt_le_incl _ _ (K7 N K9)) (lin3yb2_cover.head_twoL N K9 K41) B L) as (e0 & es & W). exact (lin3yb2_line.line_two N e0 es K9 K41 (FD N K9) St (proj1 B) W).
 - exact (lin3yb3_line.line_two_highP N K9 K41 (FD N K9) St H).
Qed.
Theorem four_lineA : crossBand k (wl k) -> LinePass N.
Proof.
 intro B. pose proof (four_specB B) as St. destruct (band_cut k _ B) as [L|H].
 - destruct (lin3yb2_high.low_nest k _ _ (PeanoNat.Nat.lt_le_incl _ _ (K7 N K9)) (lin3yb2_cover.head_fourL N K9 K41) B L) as (e0 & es & W). exact (lin3ya9_lline.line_late N e0 es K9 K41 (FD N K9) St (proj1 B) W).
 - exact (lin3yb3_line.line_four_highP N K9 K41 (FD N K9) St H).
Qed.
End Line.
End lin3yb3_cover.

Module lin3ya5_stops.
(* The stop of each route, for every level. CrossTwo and CrossFour go by lin3yb3_cover, the fourth merge on 11 a <= 75 w, 5 w < a by lin3ya5_side,
   lin3ya5_line and lin3ya4_rear4, the rest by the older covers.
   reg_stop : pinch and fold (k mod 4 = 2, 3): StopAt. kid_stop : the child (k mod 4 = 0): StopM. rear_stop : the child behind the shorter child:
   RearStop. line_stop : the line (k mod 4 = 1, k >= 9): LineGood, or LINE_lean (the lean ending, asked by number); lean_kind : LINE_lean gives leanStop.
   line_off : a rest for each of the three endings LineGood gives stepAt k, or LINE_lean k, or the rests' own case GT.
   StopM and RearStop say nothing without the root they are read at. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e35_kap lin3xw5_cover.
Local Notation pK := lin3e83_law.pK.
Local Notation StopM := lin3xu1_kid.StopM.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3h92_meter.lastTurnL lin3h92_meter.measuredL.
Lemma low_cross k w : (60*w<13*2^pK k /\ 4091*2^pK k<19208*w)%Z -> lin3yb3_cover.crossBand k w.
Proof. intros (H1 & H2). pose proof (lin3xv1_cover.pow_pos k). split;[exact H1|lia]. Qed.
(* Pinch and fold *)
Theorem reg_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xv1_cover.StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (lin3xv1_cover.pow_pos k) as A0.
 destruct (lin3xv1_cover.stop_cover n0 z Kz Z1 P64 Rt) as [H|[H|[H|H]]];fold n in H;try (fold k in H);[exact H|left|left|left].
 - exact (lin3yb3_cover.two_regA n0 z Kz Z1 P64 Rt (low_cross k _ (proj1 H))).
 - exact (lin3yb3_cover.four_regA n0 z Kz Z1 P64 Rt H).
 - apply (lin3ya5_side.quad_stop n0 z Kz Z1 P64 Rt). change (level (S n0)) with k. unfold lin3xx5_num.exactDrop. cbv zeta.
   destruct H as [(_ & H)|[(_ & [H|H])|(_ & H & _)]];cbv zeta in H;try change (level n) with k in H;clear - H A0;lia.
Qed.
(* The child *)
Theorem kid_stop n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> exists hh cb,StopM n hh cb.
Proof.
 intros k Kz K4 P64. destruct (lin3xv1_kidm.kid_cover_m n z Kz K4 P64) as [H|[H|[H|H]]];fold k in H.
 - exact H.
 - exact (lin3yb3_cover.both_m n (lin3yb3_cover.two_kidA n z Kz K4 P64 (low_cross k _ H))).
 - exact (lin3yb3_cover.both_m n (lin3yb3_cover.four_kidA n z Kz K4 P64 H)).
 - do 2 eexists. exact (lin3ya5_side.quad_stop_kid n z Kz K4 P64 (conj (proj2 H) (proj1 H))).
Qed.
Theorem rear_stop n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> exists hh cb,lin3ya4_rear0.RearStop n hh cb.
Proof.
 intros k Kz K4 P64. destruct (lin3ya4_rear4.rear_cover n z Kz K4 P64) as [H|[H|H]];[exact H| |].
 - exact (lin3yb3_cover.both_r n (lin3yb3_cover.two_kidA n z Kz K4 P64 (low_cross k _ H))).
 - exact (lin3yb3_cover.both_r n (lin3yb3_cover.four_kidA n z Kz K4 P64 H)).
Qed.
(* The line *)
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem line_stop : LineGood N \/ LINE_lean k.
Proof.
 unfold LineGood. pose proof (proj1 (lin3xw5_facts.turn_lineL k (K8 N K9))) as Top.
 destruct (Z_lt_le_dec (5*(266864896*lin3h92_meter.measuredL k (lin3h92_meter.lastTurnL k))) (2^pK k)) as [H1|H1].
 - destruct (Z_lt_le_dec (75*(266864896*lin3h92_meter.measuredL k (lin3h92_meter.lastTurnL k))) (11*2^pK k)) as [H2|H2];[pose proof (full_late N K9 K41 H2 Top);tauto|].
   left. left. exact (lin3ya5_line.line_quad_pass N K41 K9 (FD N K9) (conj H2 H1)).
 - left. left. destruct (low_modes N K9 K41 H1) as [H|[H|H]];[exact H|exact (lin3yb3_cover.two_lineA N K9 K41 (low_cross k _ H))|exact (lin3yb3_cover.four_lineA N K9 K41 H)].
Qed.
Theorem lean_kind : LINE_lean k -> lin3xx2_rest.leanStop N.
Proof. intros ((L & H) & B). exact (conj (lin3ya7_exit.late_full N K41 K9 (full_line N K9 L H)) B). Qed.
End Line.
Theorem line_off GT k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests GT k -> lin3ex1_levels.stepAt k \/ LINE_lean k \/ GT k.
Proof.
 intros K M (P & L & G). assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (line_stop (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as C. rewrite E in C. unfold LineGood in C.
 assert (S:lin3ya7_rest.stepFrom (k-4) -> lin3ex1_levels.stepAt k) by (intro H;exact (lin3ya1_cond.line_stepAt k K M H)). tauto.
Qed.
End lin3ya5_stops.
