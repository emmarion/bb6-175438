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
From L3 Require lin3yb3_route lin3yb3_site lin3yb2_reg lin3ya8_z_xu9_reg lin3xv3_num lin3h94_fold.
Local Notation dropsQ := lin3ya8_z_xu9_reg.dropsQ.
Local Notation pinch_dropsQ := lin3ya8_z_xu9_reg.pinch_dropsQ.
Local Notation fold_dropsQ := lin3ya8_z_xu9_reg.fold_dropsQ.
(* lin3yb3_reg: PINCH AND FOLD FOR ANY STOP THAT LEAVES ON K1 (size dropsQ), THE STOP AN ARGUMENT, and CrossTwo for 75/16 < R <= 5.
   k1Exit n RT : from the site, any rear, a trail that the route RT reads to dropsP.  k1_pinch, k1_fold : StopOK (new base) from k1Exit.  lin3ya8_z_xu9_reg.drop_stop_pinch, _fold are the case dropTwo (drop_k1).
   twoHigh k q : 75 x < 16 A, A <= 5 x, x = 1021 y.  two_k1; two_high_pinch, two_high_fold.  No test, no level cap. *)
Definition k1Exit n (RT:Route false n) : Prop := let m:=S n in let k:=level n in let q:=lastTurn k in
 forall rear src,siteR n rear src -> exists h a t v R mid,src -[tm]->+ mid /\ lin3h94_tail.tailAtO false n (lin3e96_ind.Lres m (Fb1R m)) h a t v R mid /\
  rt_land RT (Fb1R m) h a t v R (lin3ya8_z_xu9_route.dropsP RT (uT n) (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Theorem k1_reading_reg n RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 7<=k -> k1Exit n RT -> 4<=uT n -> dropsQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k) ->
 lin3ya3_z_xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT).
Proof.
 intros [Er Ex Ld] k q K7 B U4 Lim. unfold lin3ya3_z_xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (B rear c Site) as (h & a & t & v & R & mid & Run & At & T). fold k q in Run,At,T.
 destruct (Ld _ _ _ _ _ _ _ _ T mid At) as (dst & Run2 & At2).
 unfold lin3ya8_z_xu9_route.dropsP in At2. rewrite Er,Ex in At2. fold (dropsQ n RT) in At2.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg0.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(fold k;lia))) as Big.
 assert (Q64:64<=dropsQ n RT) by (unfold lin3ya8_z_xu9_reg.dropsQ,lin3ya8_z_xu9_route.dropsW,PK in *;clear - Sz Tg0 Big U4;lia).
 destruct (lin3xs6_z_xi9_pass.read_saved n _ _ rear dst K7 Q64 Lim At2) as (e & R3 & At3).
 exists e. split;[|exact At3]. exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Run2) R3).
Qed.
Theorem k1_stop_reg n z RT M h : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> k1Exit n RT -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT) h -> lin3ya3_z_xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT).
Proof.
 intros RG k q Kz B Sz. exact (k1_reading_reg n RT M RG ltac:(fold k;clear - Kz;lia) B (lin3v15_turn.turns_four_any n z Kz) (lin3xs6_z_xi9_pass.size_room n z _ _ _ _ Kz Sz)).
Qed.
Theorem k1_pinch n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=2 -> (forall RT,k1Exit n RT) -> lin3ya3_z_xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_pinch n0 z K4 N4)];
   unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 pose proof (route_pinch n K4) as RT0. clear RT0.
 set (Ev:=proj1 (lin3i05_law.two_left n K4)). set (Two:=proj2 (lin3i05_law.two_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(pinch_dropsQ n Ev Two) in Sz|-*. exact (k1_stop_reg n z _ _ _ (reg_pinch n Ev Two) Kz (B _) Sz).
Qed.
Theorem k1_fold n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=3 -> (forall RT,k1Exit n RT) -> lin3ya3_z_xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xi9_pass.qeSF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_fold n0 z K4 N4)];
   unfold lin3xi9_pass.qeSF,lin3v08_exit.shortSize;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
 set (Ev:=proj1 (lin3i16_three.three_left n K4)). set (One:=proj2 (lin3i16_three.three_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(fold_dropsQ n Ev One) in Sz|-*. exact (k1_stop_reg n z _ _ _ (reg_fold n Ev One) Kz (B _) Sz).
Qed.
Lemma drop_k1 n RT : 7<=level n -> 4<=uT n -> dropTwo (level n) (lastTurn (level n)) -> k1Exit n RT.
Proof.
 intros K U B rear src Site. destruct (lin3ya8_z_xu9_reg.drop_exit_route n RT rear src K B U Site) as (v & R & mid & Run & _ & At & T). do 6 eexists. split;[exact Run|]. split;[exact At|exact T].
Qed.
Definition twoHigh k q : Prop := let x:=(1021*lin3e699_pin.measured k q)%Z in (75*x<16*2^pK k /\ 2^pK k<=5*x)%Z.
Theorem two_k1 n z RT : level n=z+7 -> chooseStop (level n) (lastTurn (level n))=lin3e787_stop.CrossTwo -> twoHigh (level n) (lastTurn (level n)) -> k1Exit n RT.
Proof.
 intros Kz Stop (B1 & _) rear src (Test & Site). cbv zeta in B1. set (k:=level n) in *. set (q:=lastTurn k) in *. assert (K7:7<=k) by (clear -Kz;lia). rewrite Stop in Test,Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3yb2_reg.two_meter k K7) as (_ & Y). fold q in Y.
 destruct (lin3yb3_site.two_pairH n q rear src K7 eq_refl Test ltac:(fold k;rewrite Y;exact B1) Site) as (vs & g & p & rest & Rt & mid & Run & Rear & A4 & X & N & _ & Ex & P5 & Cap & At).
 fold k in Rear,A4,X,Ex,P5,Cap,At.
 do 6 eexists. split;[exact Run|]. split;[exact At|].
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U4. unfold lin3v08_fold.uT in U4 |- *. fold k q in U4 |- *. replace (18+4*q+2) with (20+4*q) in U4 |- * by (clear;lia).
 exact (lin3yb3_route.drops_landR false n RT (Fb1R (S n)) (20+4*q) _ (S (3+2*(q+2))) vs g p rest Rt _ eq_refl K7 ltac:(clear;lia) U4 (conj A4 (conj X (conj N (conj Ex (conj P5 Cap))))) Rear).
Qed.
Theorem two_high_pinch n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=2 -> chooseStop k q=lin3e787_stop.CrossTwo -> twoHigh k q -> StopOK n z (S q).
Proof. intros n k q Kz Z1 M St B. exact (k1_pinch n0 z Kz Z1 M (fun RT=>two_k1 n z RT Kz St B)). Qed.
Theorem two_high_fold n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 1<=z -> k mod 4=3 -> chooseStop k q=lin3e787_stop.CrossTwo -> twoHigh k q -> StopOK n z (S q).
Proof. intros n k q Kz Z1 M St B. exact (k1_fold n0 z Kz Z1 M (fun RT=>two_k1 n z RT Kz St B)). Qed.
