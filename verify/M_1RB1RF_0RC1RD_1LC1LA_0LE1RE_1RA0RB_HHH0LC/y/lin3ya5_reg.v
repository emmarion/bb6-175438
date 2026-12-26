From BusyCoq Require Individual62 TM.
From L3 Require lin3e709_walk lin3h94_tail lin3i16_three.
From L3 Require lin3xu9_two lin3ya8_z_xu9_two.
From L3 Require lin3e20_zone lin3e456_mar lin3e700_space lin3e705_end lin3f01_enter lin3f01_site lin3i05_law lin3i08_pass.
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
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3xs6_z_v04_pass lin3e93_sweep.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e20_zone lin3e227_relay lin3e257_measured lin3e395_band lin3e456_mar lin3e504_hist lin3e659_bound lin3e700_space lin3e705_end lin3e707_token lin3e714_train lin3f01_site lin3f27_link lin3i08_pass lin3v08_exit lin3v08_fold lin3v14_twin lin3v15_turn.
From L3 Require lin3f01_enter lin3ex4_pass lin3v15_turn.
From L3 Require lin3i08_pass lin3e395_band lin3e456_mar.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route lin3xt6_three lin3ya3_z_xt6_three lin3ya8_z_xt6_three.
From L3 Require Import lin3xt6_reg lin3ya8_z_xt6_reg.
From L3 Require lin3ya8_z_xu9_route lin3xs4_stop lin3ya3_z_xs4_stop lin3xi9_pass lin3xs6_z_xi9_pass lin3e699_pin lin3v08_exit lin3ex4_pass lin3e37_lean lin3e96_ind lin3f01_trail lin3f01_enter lin3e20_zone lin3h05_origin lin3e227_relay lin3e700_space lin3f01_site.
From L3 Require Import lin3xu9_reg.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Open Scope nat_scope.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require lin3ya5_num lin3ya5_lift lin3ya5_site lin3ya5_route lin3w60_step lin3w23_marker lin3e705_gate lin3e715_saved lin3xs6_z_i08_root lin3xs6_z_i03_front lin3ya8_z_xu6_reg lin3w48_c_w16_fold lin3h94_tail lin3e83_law lin3e787_pair.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation onePass := lin3ya3_z_xs4_stop.onePass.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation uS := lin3w60_step.uS.
Local Notation quadDrop := lin3ya5_num.quadDrop.
Local Notation sideR := lin3ya5_route.sideR.
(* lin3ya5_reg: THE STOP PART OF THE FOURTH MERGE'S SHORTER CHILD ON PINCH AND FOLD: one law (quad_exit) for any Route, one proof of the parts over RegRoute.
   Test: quadDrop b k q with b = the side of the route's register at the last turn.  Exit: KV, turned by the first saved marker to the front FE.  Over the base, no level cap. *)
Definition quadQ n (RT:Route false n) := lin3ya5_route.quadW RT (uS n) (S (S (3+2*(lastTurn (level n)+2)))).
Theorem quad_exit n z (RT:Route false n) rear src : let m:=S n in let k:=level n in let q:=lastTurn k in
 let h:=S (S (S (S (18+4*q)))) in let a:=lin3h94_tail.trailIndexO k false h in let t:=S (S (3+2*(q+2))) in
 k=z+7 -> quadDrop (sideR RT (uS n)) k q -> siteR n rear src ->
 exists v R mid,src -[tm]->+ mid /\ (lin3e37_lean.L6K k<=v)%N /\ lin3h94_tail.tailAtO false n (lin3e96_ind.Lres m (Fb1R m)) h a t v R mid /\
  rt_land RT (Fb1R m) h a t v R (lin3ya5_route.quadP RT (uS n) t) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h a t Kz B (_ & Site). assert (K7:7<=k) by (clear -Kz;lia). fold k q in Site.
 rewrite (lin3ya5_num.drop_choose _ k q B) in Site. cbn [lin3e787_site.selected] in Site.
 pose proof (lin3ya5_num.drop_spec _ k K7 B) as Test. pose proof (lin3ya5_num.drop_side _ k K7 B) as Band.
 destruct (lin3ya5_site.quad_pair n _ q rear src K7 eq_refl Test Band Site) as (v & vs & g & p & rest & G0 & Rt & mid & Run & Pay & Bv & Rear & RP & RN & At).
 fold k in Pay,Bv,Rear,RP,RN,At.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold k q in Cnt.
 pose proof (proj1 (lin3e700_space.room_to_cross n K7)) as L. fold k q in L.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (Eu:lin3h94_tail.turnsLeftO false m h=uS n).
 { unfold uS,lin3e705_gate.tailPairs. fold k q m. change (lin3h94_tail.turnsLeftO false m h) with (turnsLeft m h). f_equal. unfold h. clear. lia. }
 pose proof (lin3ya5_route.quad_land false n RT (Fb1R m) q v vs g p rest G0 Rt (lin3e20_zone.trailRuns (previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [origin];lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [origin];lia).
 rewrite Ej,Ed in T. change (S (S (S (S (lin3h05_origin.pairsO false q))))) with h in T. fold m in T. rewrite Eu in T.
 exists v,(lin3e20_zone.trailRuns (vs++[g]) Rt),mid. split;[exact Run|]. split;[exact Pay|]. split;[exact At|].
 exact (T L Cnt Test U4 Pay Bv Rear RP RN).
Qed.
Theorem quad_drop_reading n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> (64<=lin3e83_law.pK k)%Z -> quadDrop (sideR RT (uS n)) k q ->
 quadQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q<=lin3e714_train.limit (upperP k) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (quadQ n RT-1).
Proof.
 intros RG k q Kz P64 B Lim. pose proof RG as [Er Ex Ld]. assert (K7:7<=k) by (clear -Kz;lia).
 unfold lin3ya3_z_xs4_stop.onePass. cbv zeta. fold k q. intros rear c Site.
 destruct (quad_exit n z RT rear c Kz B Site) as (v0 & R & src & Run0 & Pay & At & L). fold k q in Pay,At,L.
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (mid & Run & e & W' & G' & t' & Qe & Rest). clear L.
 set (m:=S n) in *. set (gs:=previousGaps k q) in *. set (w:=quadQ n RT) in *.
 destruct (lin3ya8_z_xu6_reg.size_floor n RT M RG) as (P0 & W1 & _ & Tg0). fold m in P0,Tg0.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & Tg). cbv zeta in Len. fold gs in Len,Tg.
 pose proof (lin3w23_marker.last_marker k K7 P64) as J0. fold q in J0.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (Q64:64<=w).
 { unfold w,quadQ,lin3ya5_route.quadW. rewrite Ex. fold k m. change (lin3h94_tail.tailSeedO false m) with (tailSeed m). clear -W1 Tg0. unfold PK. lia. }
 assert (Pa:lin3xs6_z_i03_front.passedM (M (Fb1R m)) m false w 3 (lin3e20_zone.trailRuns gs rear) mid).
 { exists e,W',G',t'. split;[|exact Rest]. unfold lin3h96_walk.deadR. change (S m+2) with k. unfold lin3ya5_route.quadP in Qe. fold k m in Qe. rewrite Er,Ex in Qe. exact Qe. }
 rewrite <-Len in Lim,J0|-*.
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct gs as [|g0 gs'] eqn:Eg;[cbn [length] in J0;lia|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (lin3xs6_z_i08_root.met_turn _ m w g0 gs' rear mid P0 Tg1 Q64 ltac:(clear -Lim;lia) Pa) as (d1 & R1 & Pa1).
 destruct (lin3xs6_z_i08_root.met_gaps _ m w gs' rear d1 P0 Tg2 Q64 ltac:(clear -Lim;lia) Pa1) as (d2 & R2 & Pa2).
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
Theorem quad_drop_reg RT M : RegRoute n RT M -> quadDrop (sideR RT (uS n)) k q -> sizeP n z (M (Fb1R (S n))) lin3f27_link.FE (quadQ n RT-1) (18+4*q+2) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (quadQ n RT-1).
Proof.
 intros RG B Sz. assert (Rm:quadQ n RT-1+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 apply (quad_drop_reading n z RT M RG Kz P64 B). fold k q. clear -Rm. lia.
Qed.
Theorem quad_drop_pinch : k mod 4=2 -> quadDrop (lin3e709_walk.lastSide true (uS n)) k q -> StopOK n z (S q).
Proof.
 intros M2 B. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap. pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 assert (Sz:sizeP n z (mP n) lin3f27_link.FE (quadQ n (route_odd n Ev Two)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold quadQ,lin3ya5_route.quadW,lin3ya5_route.sideR,route_odd,lin3h94_tail.tailSeedO. cbn [rt_w rt_f rt_x]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q.
   assert (C:(if lin3e709_walk.lastSide true (uS n) then 0 else 1)<=1) by (destruct (lin3e709_walk.lastSide true (uS n));lia).
   revert C. generalize (if lin3e709_walk.lastSide true (uS n) then 0 else 1). intros c C.
   rewrite Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -C Sw Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (quad_drop_reg _ _ (reg_pinch n Ev Two) B Sz)]|exact Sz].
Qed.
Theorem quad_drop_fold : k mod 4=3 -> quadDrop (lin3e709_walk.lastSide false (uS n)) k q -> StopOK n z (S q).
Proof.
 intros M3 B. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 assert (Sz:sizeP n z (mF n) lin3f27_link.FE (quadQ n (route_even false n Ev One)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold quadQ,lin3ya5_route.quadW,lin3ya5_route.sideR,route_even,lin3h94_tail.tailSeedO. cbn [rt_w rt_f rt_x]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite One,Ev. fold k q.
   assert (C:(if lin3e709_walk.lastSide false (uS n) then 0 else 1)<=1) by (destruct (lin3e709_walk.lastSide false (uS n));lia).
   revert C. generalize (if lin3e709_walk.lastSide false (uS n) then 0 else 1). intros c C.
   rewrite Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -C Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (quad_drop_reg _ _ (reg_fold n Ev One) B Sz)]|exact Sz].
Qed.
End Parts.
