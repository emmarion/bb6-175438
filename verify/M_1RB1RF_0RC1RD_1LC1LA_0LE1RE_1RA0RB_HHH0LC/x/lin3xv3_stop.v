From BusyCoq Require Individual62 TM.
From L3 Require lin3xp0_site lin3xp0_three.
From L3 Require lin3b2_rle lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3i03_meter lin3i05_law lin3i08_pass lin3r_rules lin3v04_pass lin3v09_site lin3v16_threes lin3v21_three.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From L3 Require lin3xp0_stop lin3xn0_fold lin3xq9_fold lin3e36_res lin3f01_enter lin3ex4_pass lin3w48_c_w16_fold lin3xp0_site lin3xp0_read lin3v21_cthree lin3v15_turn lin3e715_saved.
From L3 Require lin3xt6_core lin3xt6_route lin3xt6_three lin3xp0_three lin3xp0_threes lin3xp0_read lin3xp0_stop lin3xq9_fold lin3xq9_stop lin3i47_metfront lin3v04_pass lin3i08_pass lin3e395_band lin3e456_mar lin3xn0_fold lin3v21_cthree.
From L3 Require Import lin3xt6_core lin3xt6_route lin3xt6_three.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3xt6_reg lin3xu6_route lin3xu6_exit.
From L3 Require lin3xs4_stop lin3xm8_room lin3xm8_site lin3xm8_facts lin3v14_cross lin3v16_four lin3v21_four lin3w24_room lin3i08_root lin3i03_front lin3ex4_pass lin3e227_relay lin3e787_stop lin3w48_c_w24_fold lin3v09_site.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation readR := lin3ex4_pass.readR.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
From L3 Require Import lin3xu6_reg.
From L3 Require lin3w48_c_w16_fold lin3xv3_num lin3xv3_site lin3xv3_route lin3xv3_cross lin3xu9_two lin3w60_step lin3w23_marker lin3e705_gate lin3h94_tail lin3h96_series lin3w03_size lin3w11_size lin3e224_class.
(* lin3xv3_stop: THE STOP PART OF CROSSFOUR FROM R = 4.69519 TO 5 (fourDrop: 19208 w <= 4091*2^pK, 2^pK <= 5 w, w = 1021*256*1021*measured), PINCH AND FOLD, any rear, any parity of the last turn.
   One proof over lin3xt6_reg.RegRoute.  Exit: KV, turned by the first saved marker to the front FE.  No number test, no cap, no width.  Mentions the old base through olderP. *)
Local Notation fourDrop := lin3xv3_site.fourDrop.
Local Notation uS := lin3w60_step.uS.
Definition olderQ n (RT:Route false n) := lin3xv3_route.olderW RT (uS n) (S (S (3+2*(lastTurn (level n)+2)))).
Theorem four_drop_route n z (RT:Route false n) rear src : let m:=S n in let k:=level n in let q:=lastTurn k in
 let h:=S (S (S (S (18+4*q)))) in let a:=lin3h94_tail.trailIndexO k false h in let t:=S (S (3+2*(q+2))) in
 k=z+7 -> rt_x RT=1 -> chooseStop k q=CrossFour -> fourDrop k q -> lin3xs4_stop.siteR n rear src ->
 exists R mid,src -[tm]->+ mid /\ lin3h94_tail.tailAtO false n (lin3e96_ind.Lres m (Fb1R m)) h a t (lin3e37_lean.L6K k) R mid /\
  rt_land RT (Fb1R m) h a t (lin3e37_lean.L6K k) R (lin3xv3_route.olderP RT (uS n) t) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h a t Kz X1 Stop B (_ & Site). assert (K7:7<=k) by (clear -Kz;lia). fold k q in Site. rewrite Stop in Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3xv3_site.four_drops n q rear src K7 eq_refl Stop B Site)
  as (vs & g & p & rest & Rt & cr & mid & Run & _ & Rear & RP & RN & A4 & X & Ex & P5 & Cap & At).
 cbv zeta in A4,X,Ex,P5,Cap,At. fold k in Rear,RP,RN,A4,X,Ex,P5,Cap,At. change (S (S (S (S (18+4*q))))) with h in A4,X,Ex,P5,Cap,At. fold a in A4,X,Ex,P5,Cap,At. fold t in Ex,P5,Cap,At.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold k q in Cnt.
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
 exact (T Ser ltac:(clear -Sm Cs U4;lia) ltac:(unfold t in *;clear -Sm Cs U4;lia) (lin3xu9_two.lean_broad k K7) Rear RP RN).
Qed.
Theorem four_drop_reading n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> (64<=lin3e83_law.pK k)%Z -> chooseStop k q=CrossFour -> fourDrop k q ->
 olderQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q<=lin3e714_train.limit (upperP k) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (olderQ n RT-1).
Proof.
 intros RG k q Kz P64 Stop B Lim. pose proof RG as [Er Ex Ld]. assert (K7:7<=k) by (clear -Kz;lia).
 unfold lin3xs4_stop.onePass. cbv zeta. fold k q. intros rear c Site.
 destruct (four_drop_route n z RT rear c Kz Ex Stop B Site) as (R & src & Run0 & At & L). fold k q in At,L.
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (mid & Run & e & W' & G' & t' & Qe & Rest). clear L.
 set (m:=S n) in *. set (gs:=previousGaps k q) in *. set (w:=olderQ n RT) in *.
 destruct (size_floor n RT M RG) as (P0 & W1 & _ & Tg0). fold m in P0,Tg0.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & Tg). cbv zeta in Len. fold gs in Len,Tg.
 pose proof (lin3w23_marker.last_marker k K7 P64) as J0. fold q in J0.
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
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Stop : chooseStop k q=CrossFour.
Hypothesis B : fourDrop k q.
Theorem four_drop_reg RT M : RegRoute n RT M -> sizeP n z (M (Fb1R (S n))) lin3f27_link.FE (olderQ n RT-1) (18+4*q+2) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (olderQ n RT-1).
Proof.
 intros RG Sz. assert (Rm:olderQ n RT-1+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 apply (four_drop_reading n z RT M RG Kz P64 Stop B). fold k q. clear -Rm. lia.
Qed.
Theorem four_drop_pinch : k mod 4=2 -> StopOK n z (S q).
Proof.
 intro M2. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap. pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 assert (Sz:sizeP n z (mP n) lin3f27_link.FE (olderQ n (route_odd n Ev Two)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold olderQ,lin3xv3_route.olderW,route_odd,lin3h94_tail.tailSeedO. cbn [rt_w rt_f]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q.
   assert (C:(if lin3e709_walk.lastSide true (uS n) then 0 else 1)<=1) by (destruct (lin3e709_walk.lastSide true (uS n));lia).
   revert C. generalize (if lin3e709_walk.lastSide true (uS n) then 0 else 1). intros c C.
   rewrite Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -C Sw Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (four_drop_reg _ _ (reg_pinch n Ev Two) Sz)]|exact Sz].
Qed.
Theorem four_drop_fold : k mod 4=3 -> StopOK n z (S q).
Proof.
 intro M3. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 assert (Sz:sizeP n z (mF n) lin3f27_link.FE (olderQ n (route_even false n Ev One)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold olderQ,lin3xv3_route.olderW,route_even,lin3h94_tail.tailSeedO. cbn [rt_w rt_f]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite One,Ev. fold k q.
   assert (C:(if lin3e709_walk.lastSide false (uS n) then 0 else 1)<=1) by (destruct (lin3e709_walk.lastSide false (uS n));lia).
   revert C. generalize (if lin3e709_walk.lastSide false (uS n) then 0 else 1). intros c C.
   rewrite Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -C Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (four_drop_reg _ _ (reg_fold n Ev One) Sz)]|exact Sz].
Qed.
End Parts.
