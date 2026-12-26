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
From L3 Require lin3yb2_route lin3xw6_chain lin3f01_enter lin3e368_origin lin3e137_cnt.
From L3 Require lin3e92_inv lin3e699_space lin3e699_bound lin3e525_relay lin3e134_tok lin3e224_class lin3w48_c_w24_fold lin3v16_four lin3h96_series lin3f01_site.
From L3 Require Import lin3e83_law.
From L3 Require lin3ya5_walk lin3ya5_route lin3ya5_lift lin3xv3_num lin3xv3_cross lin3h94_fold lin3yb3_site lin3xw6c_site.
(* lin3yb3_route: THE READING BEHIND ANY CASCADE WHOSE WORD HAS THE WEAK PRICE (lin3xv3_num.dropsRearR), ONCE OVER Route: any origin, any route (head digit 1 or 0), either parity of the last turn.  Over the base, no level cap.
   dropsRearR and dropFacts are what lin3yb3_site and lin3xw6c_cross.cross_tailA leave.
   drops_landR : the rear Rr directly behind the word (CrossTwo): exit lin3ya8_z_xu9_route.dropsP;  older_landR : the older word in between (CrossFour): exit lin3ya5_route.quadP. *)
Definition dropFacts o n h a t : Prop := let ka:=level n in
 4<=a /\ firstIndex o h=i0K ka+a /\ 2*h+4<=cntA (S n) o /\ lin3e92_inv.expOK (i0K ka+(a-2)) (2+t) /\ (2^pK ka<=5*Yq ka (i0K ka+(a-2)) (2+t))%Z /\ (lin3e92_crossz.capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z.
Lemma facts_series o n h a t : a=lin3h94_tail.trailIndexO (level n) o h -> 7<=level n -> 3<=t -> dropFacts o n h a t -> let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3f11_walk.seriesW ka (lin3e37_lean.L6K ka) t (lin3h94_tail.tailSeedO o (S n)+1) u (lin3e108_l1s.trlO ka (i0K ka+(a-2)) t (lin3e37_lean.L6K ka) [] (lin3h94_fold.finalPlanO o n h)) /\ (4<=u -> u<=P0K ka /\ t<=P0K ka).
Proof.
 intros Ea K7 T3 (A4 & X & N & Ex & P5 & Cap) ka u. fold ka in Ea,K7,A4,X,Ex,P5,Cap.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (lin3xv3_cross.cross_series o n h t (lin3e37_lean.L6K ka)) as Se. cbv zeta in Se. fold ka in Se. rewrite <-Ea in Se.
 destruct (Se A4 X N T3 Ex ltac:(clear -P5 Pos;lia) Cap (N.le_refl _)) as (Ser & _ & _). split;[exact Ser|]. intro U4.
 pose proof (lin3h96_series.count_smallO o n) as Cs. fold ka in Cs.
 destruct (lin3h94_tail.turns_specO o (S n) h N) as (_ & L). fold u in L.
 assert (O1:lin3e368_origin.origin o<=1) by (destruct o;cbn;lia).
 clear -L X A4 Ex N Cs U4 O1. unfold lin3e92_inv.expOK,firstIndex in *. lia.
Qed.
Theorem drops_landR o n (RT:Route o n) Fb h a t vs g p rest R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 a=lin3h94_tail.trailIndexO ka o h -> 7<=ka -> 3<=t -> 4<=u -> dropFacts o n h a t -> lin3xv3_num.dropsRearR ka vs g p rest R Rr ->
 rt_land RT Fb h a t (lin3e37_lean.L6K ka) (trailRuns (vs++[g]) R) (lin3ya8_z_xu9_route.dropsP RT u t) Rr.
Proof.
 intros ka u Ea K7 T3 U4 Fa Rear. destruct (facts_series o n h a t Ea K7 T3 Fa) as (Ser & Sm). cbv zeta in Ser,Sm. fold ka u in Ser,Sm. destruct (Sm U4) as (Ub & Tb). destruct Fa as (A4 & Xa & Hc & _). fold ka in Xa.
 pose proof (lin3ya5_lift.rear_side ka (lin3e709_walk.lastSide (rt_f RT) u) _ _ _ _ _ _ Rear) as (Pj & Pl & Bvs & Bg & Rg & HR & Wp).
 assert (K:3<=ka) by (clear -K7;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3ya5_walk.drops_walkB (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t _ vs p _ g rest d0 Pj Pl X1 Xf R0 R1 K Ser (conj U4 Ub) ltac:(lia) ltac:(lia) Sz (lin3xu9_two.lean_broad ka K7) Bvs Bg Rg Wp D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold lin3ya8_z_xu9_route.dropsP,lin3ya8_z_xu9_route.dropsW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+(2*PK ka+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Theorem older_landR o n (RT:Route o n) Fb h a t vs g p rest G0 R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 a=lin3h94_tail.trailIndexO ka o h -> 7<=ka -> 3<=t -> 4<=u -> dropFacts o n h a t -> lin3xv3_num.dropsRearR ka vs g p rest R (lin3f01_enter.olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a t (lin3e37_lean.L6K ka) (trailRuns (vs++[g]) R) (lin3ya5_route.quadP RT u t) Rr.
Proof.
 intros ka u Ea K7 T3 U4 Fa Rear RP RN. destruct (facts_series o n h a t Ea K7 T3 Fa) as (Ser & Sm). cbv zeta in Ser,Sm. fold ka u in Ser,Sm. destruct (Sm U4) as (Ub & Tb). destruct Fa as (A4 & Xa & Hc & _). fold ka in Xa.
 exact (lin3ya5_route.quad_route o n RT Fb h a t _ vs g p rest G0 R Rr A4 Xa Hc Ser (conj U4 Ub) ltac:(fold ka;lia) (lin3xu9_two.lean_broad ka K7) (lin3ya5_lift.rear_side _ _ _ _ _ _ _ _ Rear) RP RN).
Qed.
