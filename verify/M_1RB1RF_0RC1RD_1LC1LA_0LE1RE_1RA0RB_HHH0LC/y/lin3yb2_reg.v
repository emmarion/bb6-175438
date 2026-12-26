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
(* lin3yb2_reg: LATE AND NESTED LATE CROSSTWO ON PINCH AND FOLD, any depth, below 60/13: one law (two_exit) for any Route, one proof of the parts over RegRoute.
   kv_pass     : ANY stop law that ends on KV, digit 1, residue 3, size w, is turned by the first saved marker to the front FE, size w - 1 (the last half of lin3ya5_reg.quad_drop_reading, the law an argument).
   two_pinch, two_fold : StopOK (new base).  Size: that of lin3ya5_reg.quadQ with side term 0.  No test, no level cap. *)
Local Notation T0 k := (tokJ k (20+8*(lastTurn k+2)+2) (S (3+2*(lastTurn k+2))+2)).
Local Notation nestW := lin3xw6_chain.nestW.
Definition twoQ n (RT:Route false n) := lin3yb2_route.lateW RT (turnsLeft (S n) (19+4*lastTurn (level n))) (S (3+2*(lastTurn (level n)+2))).
Lemma two_meter k : 7<=k -> let q:=lastTurn k in lin3e92_inv.expOK (20+8*(q+2)+2) (S (3+2*(q+2))+2) /\ Yq k (20+8*(q+2)+2) (2+S (3+2*(q+2)))=(1021*lin3e699_pin.measured k q)%Z.
Proof.
 intros K7 q. pose proof (lin3e699_space.mature_room k K7) as MR. pose proof (proj1 (lin3e699_bound.turn_spec k K7)) as L. fold q in L.
 assert (LE:lin3e224_class.largeExp k (20+8*(q+2)) (3+2*(q+2))) by (apply lin3e525_relay.current_range;clear -MR L;lia). unfold lin3e224_class.largeExp in LE.
 assert (U:Yq k (20+8*(q+2)) (2+(3+2*(q+2)))=lin3e699_pin.measured k q) by exact (lin3e699_guard.meter_formula k (q+2)).
 pose proof (lin3e134_tok.Yq_i2 k ltac:(clear -K7;lia) (20+8*(q+2)) (S (2+(3+2*(q+2)))) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (lin3e134_tok.Yq_j1 k ltac:(clear -K7;lia) (20+8*(q+2)) (2+(3+2*(q+2))) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 split;[unfold lin3e92_inv.expOK;lia|]. replace (2+S (3+2*(q+2))) with (S (2+(3+2*(q+2)))) by lia. lia.
Qed.
Theorem two_exit n z (RT:Route false n) e0 es rear src : let m:=S n in let k:=level n in let q:=lastTurn k in
 let h:=20+4*q in let a:=lin3h94_tail.trailIndexO k false (19+4*q)+2 in let t:=S (3+2*(q+2)) in
 k=z+7 -> chooseStop k q=lin3e787_stop.CrossTwo -> (60*(1021*lin3e699_pin.measured k q)<13*2^pK k)%Z -> nestW k e0 es (T0 k) -> siteR n rear src ->
 exists R mid,src -[tm]->* mid /\ lin3h94_tail.tailAtO false n (lin3e96_ind.Lres m (Fb1R m)) h a t (lin3e37_lean.L6K k) R mid /\
  rt_land RT (Fb1R m) h a t (lin3e37_lean.L6K k) R (lin3yb2_route.lateP RT (turnsLeft m (19+4*q)) t) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h a t Kz Stop Lo Win (Test & Site). assert (K7:7<=k) by (clear -Kz;lia). fold k q in Test,Site. rewrite Stop in Test,Site.
 destruct (two_meter k K7) as (Ex & Y). fold q in Ex,Y.
 destruct (lin3yb2_route.two_pair n q rear e0 es src K7 eq_refl Test ltac:(fold k;rewrite Y;exact Lo) Win Site) as (mid & w & Run & Gs & At & Ser & A4 & X & N & Ex2).
 fold k in Run,Gs,At,Ser,A4,X,N,Ex2. fold m in Ser,At,N.
 pose proof (lin3w48_c_w24_fold.turns_four3 n z Kz) as U4. unfold lin3v16_four.uFour in U4. fold m k q in U4.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k m in Cs.
 destruct (turns_spec m (19+4*q) ltac:(clear -N;lia)) as (_ & Tl). destruct (turns_spec m (18+4*q+3) ltac:(pose proof (lin3f01_site.last_room n K7) as C;fold k q m in C;clear -C;lia)) as (_ & Tl3).
 exists (lin3yb2_route.lateRearT k (T0 k) e0 es w (lin3e20_zone.trailRuns (previousGaps k q) rear)),mid. split;[exact Run|]. split;[exact At|].
 exact (lin3yb2_route.late_land false n RT (Fb1R m) (19+4*q) (lin3h94_tail.trailIndexO k false (19+4*q)) t (20+8*(q+2)+2) (S (3+2*(q+2))+2) e0 es w (lin3e20_zone.trailRuns (previousGaps k q) rear) K7 A4 X N ltac:(clear;lia) Ex Win Ser
  ltac:(fold k m;change (lin3h94_tail.turnsLeftO false m (19+4*q)) with (turnsLeft m (19+4*q));clear -Tl Tl3 U4 Cs;lia) ltac:(fold k;unfold t;clear -N Cs;lia) Gs).
Qed.
(* any stop law ending on KV: the turn at the first saved marker *)
Theorem kv_pass n M w : 7<=level n -> (64<=lin3e83_law.pK (level n))%Z -> let k:=level n in let q:=lastTurn k in 128<=upperP (S (S n)+2) -> 64<=w ->
 (forall rear src,siteR n rear src -> exists mid,src -[tm]->+ mid /\ lin3xs6_z_i03_front.passedM (M (Fb1R (S n))) (S n) false w 3 (lin3e20_zone.trailRuns (previousGaps k q) rear) mid) ->
 w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q<=lin3e714_train.limit (upperP k) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (w-1).
Proof.
 intros K7 P64 k q P0 Q64 Law Lim. unfold lin3ya3_z_xs4_stop.onePass. cbv zeta. fold k q. intros rear c Site.
 destruct (Law rear c Site) as (mid & Run & Pa).
 set (m:=S n) in *. set (gs:=previousGaps k q) in *.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & Tg). cbv zeta in Len. fold gs in Len,Tg.
 pose proof (lin3w23_marker.last_marker k K7 P64) as J0. fold q in J0.
 rewrite <-Len in Lim,J0|-*.
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct gs as [|g0 gs'] eqn:Eg;[cbn [length] in J0;lia|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (lin3xs6_z_i08_root.met_turn _ m w g0 gs' rear mid P0 Tg1 Q64 ltac:(clear -Lim;lia) Pa) as (d1 & R1 & Pa1).
 destruct (lin3xs6_z_i08_root.met_gaps _ m w gs' rear d1 P0 Tg2 Q64 ltac:(clear -Lim;lia) Pa1) as (d2 & R2 & Pa2).
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
 replace (w-1+S (length gs')) with (w+length gs') by (clear -Q64;lia). exact Pa2.
Qed.
Section Parts.
Variables (n0 z e0:nat) (es:list nat).
Let n := S n0.
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Stop : chooseStop k q=lin3e787_stop.CrossTwo.
Hypothesis Lo : (60*(1021*lin3e699_pin.measured k q)<13*2^pK k)%Z.
Hypothesis Win : nestW k e0 es (T0 k).
Lemma turns_up : turnsLeft (S n) (19+4*q)=uS n+3.
Proof.
 pose proof (lin3f01_site.last_room n ltac:(fold k;clear -Kz;lia)) as Rm. fold k q in Rm. unfold uS,lin3e705_gate.tailPairs. fold k q.
 destruct (turns_spec (S n) (19+4*q) ltac:(clear -Rm;lia)) as (_ & L1). destruct (turns_spec (S n) (18+4*S q) ltac:(clear -Rm;lia)) as (_ & L2). clear -L1 L2. lia.
Qed.
Theorem two_reg RT M : RegRoute n RT M -> sizeP n z (M (Fb1R (S n))) lin3f27_link.FE (twoQ n RT-1) (18+4*q+2) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (twoQ n RT-1).
Proof.
 intros RG Sz. assert (Rm:twoQ n RT-1+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 assert (K7:7<=k) by (clear -Kz;lia). pose proof RG as [Er Ex Ld].
 destruct (lin3ya8_z_xu6_reg.size_floor n RT M RG) as (P0 & W1 & _ & Tg0).
 apply (kv_pass n M (twoQ n RT) K7 P64 P0);fold k q.
 - unfold twoQ,lin3yb2_route.lateW. rewrite Ex. fold k q. rewrite turns_up. change (lin3h94_tail.tailSeedO false (S n)) with (tailSeed (S n)). clear -W1 Tg0. unfold PK. lia.
 - intros rear src Site. destruct (two_exit n z RT e0 es rear src Kz Stop Lo Win Site) as (R & src' & Run0 & At & L). fold k q in At,L.
   destruct (Ld _ _ _ _ _ _ _ _ L src' At) as (mid & Run & e & W' & G' & t' & Qe & Rest).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ Run0 Run)|]. exists e,W',G',t'. split;[|exact Rest].
   unfold lin3h96_walk.deadR. change (S (S n)+2) with k. unfold lin3yb2_route.lateP in Qe. fold k in Qe. rewrite Er,Ex in Qe. exact Qe.
 - clear -Rm. lia.
Qed.
Theorem two_pinch : k mod 4=2 -> StopOK n z (S q).
Proof.
 intros M2. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap. pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 assert (Sz:sizeP n z (mP n) lin3f27_link.FE (twoQ n (route_odd n Ev Two)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold twoQ,lin3yb2_route.lateW,route_odd,lin3h94_tail.tailSeedO. cbn [rt_w rt_f rt_x]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q. rewrite turns_up.
   rewrite !Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -Sw Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (two_reg _ _ (reg_pinch n Ev Two) Sz)]|exact Sz].
Qed.
Theorem two_fold : k mod 4=3 -> StopOK n z (S q).
Proof.
 intros M3. assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 assert (Sz:sizeP n z (mF n) lin3f27_link.FE (twoQ n (route_even false n Ev One)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold twoQ,lin3yb2_route.lateW,route_even,lin3h94_tail.tailSeedO. cbn [rt_w rt_f rt_x]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite One,Ev. fold k q. rewrite turns_up.
   rewrite !Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (two_reg _ _ (reg_fold n Ev One) Sz)]|exact Sz].
Qed.
End Parts.
