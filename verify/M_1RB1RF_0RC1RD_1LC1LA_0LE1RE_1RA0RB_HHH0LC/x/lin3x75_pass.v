From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3d28_dd lin3e105_skel lin3e108_l1s lin3e137_cnt lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_class lin3e224_rear lin3e227_relay lin3e308_test lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e395_band lin3e51_sweepv lin3e703_balance lin3e703_open lin3e704_size lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3f01_enter lin3f01_tight lin3f10_guard lin3f10_stage lin3f11_trail lin3f11_walk lin3f14_child lin3f16_price lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_series lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3i39_tail lin3i39_walk lin3i44_pass lin3r_rules lin3v21_tight lin3v21_walk lin3x75_room lin3x75_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e703_open lin3e703_balance lin3e704_size lin3e92_crossz lin3e224_class lin3f01_tight lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e331_unit lin3f01_tight lin3e707_train lin3f10_guard lin3f11_walk lin3f11_trail lin3e213_train lin3e216_room lin3f14_child lin3f10_stage lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3f16_price lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i44_pass lin3v21_tight lin3v21_walk lin3x75_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
Lemma end_obj (gl:N) z : lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] gl] z=Dd *> [S0]^^(N.to_nat gl) *> z.
Proof. reflexivity. Qed.
Lemma price_one o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) -> ~enables ka j d ->
 expOK i (2+d) /\ (2^pK ka<=1280*Yq ka i (2+d))%Z.
Proof.
 intros ka m k j d a i L Count Gt Bad.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ 2*d<=firstIndex o k /\ indexO o Q+8+6=i).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td & Eb).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ei;apply V;lia|exact Ex|rewrite Ei;exact Bad]. }
 exact (conj Ex Price).
Qed.
Theorem series_one_any o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 ~enables ka j d ->
 (L6K ka<=g)%N -> (3*p4 (upperP ka)<=Z.of_N g+2)%Z ->
 (seriesW ka g d (tailSeedO o m+1) u (trlO ka i d g [] (finalPlanO o n k)) \/
  seriesT ka (leanGap ka i d g) d (tailSeedO o m+1) u (trlO ka i d g [] (finalPlanO o n k)) /\ (14<tokJ ka (i+2) (d+2))%Z) /\
 1<=u /\ 2*d+2*u<=cntA m o+2 /\ i+2=j.
Proof.
 intros ka m k j d a u i L Count Gt Bad Pay Pay3.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ 2*d<=firstIndex o k /\ indexO o Q+8+6=i).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td & Eb).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ei;apply V;lia|exact Ex|rewrite Ei;exact Bad]. }
 assert (N:2*k+4<=cntA m o) by lia.
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m k N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 pose proof (count_tight ka i d _ _ v B D Ex H Price) as Ct.
 assert (Exp:expOK i (d+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct Gt as (_ & _ & _ & (En & _)). rewrite Eb in En.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d,twoExtra;lia))). }
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) d) as [Le|Lt].
 { left. exact (plan_seriesW ka _ _ v i d g K B D Ct (or_introl Le) H Exp Pay C). }
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
 - right. unfold leanGap.
   exact (plan_seriesT ka _ _ v i d g p K B D ltac:(lia) Tg (or_intror (room_token ka i d g K ltac:(unfold d,twoExtra;lia) Ex Price Pay3)) H Exp Pay C).
 - left. exact (plan_seriesW ka _ _ v i d g K B D Ct (or_intror Tg) H Exp Pay C).
Qed.
Theorem pass_oneS_odd o n Fb Q s0 m0 Rr :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 let g:=(bigToken s0 m0-2)%N in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> b=false ->
 4<=u ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q c,StepM d0 obj len e /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ c=3 /\
  entryR 9 (p4 (upperP ka)) b q c e /\
  den (rearRunsO o n k a d g Rr) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m k j d a u i g b Ev Lc L Count Gt Cd Bad Od U4 d0 (P & D0).
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K Gt) Cd))). }
 destruct (carried_token ka _ _ s0 m0 K Gt Cd) as ((Tlo & Thi) & Tm).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s0 m0)-2)%Z).
 { unfold g. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in Tlo,Thi,Tm.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact Tm. }
 assert (G3:(3*p4 (upperP ka)<=Z.of_N g+2)%Z) by (pose proof (lin3e213_train.four_pos (upperP ka));lia).
 destruct (series_one_any o n Q g L Count Gt Bad Pay
   G3) as (Ser & U1 & Sm & _).
 fold ka m k j d a u i in Ser,Sm.
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:d<=P0K ka) by lia.
 assert (C:PK ka+7+u*(PK ka+3)+d+2<=lin3e707_train.ceiling ka+(2+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). nia. }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 assert (PKb:422<=PK ka) by (unfold PK;lia).
 assert (Mu:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Fp:(0<p4 (upperP ka))%Z) by lia.
 destruct Ser as [SerW|(SerT & T14)].
 { destruct (series_walkR 8 ka g d _ u _ R8 K SerW false (PK ka+7) d0
   ltac:(unfold PK;lia) C D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 destruct (gap_entryR 8 ka b w1 xs g (p4 (upperP ka)) d1 R8 R9 K ltac:(lia) ltac:(destruct b;lia) Bx Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:(unfold upperP,Pnx;lia))
   ltac:(lia) Lv) as (e & V & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V)) as Run.
 do 2 eexists. exists e,(w1+length xs+(if b then 0 else 1)),(resE b xs g).
 split;[exact Run|]. split;[destruct b;lia|]. split.
 - unfold resE. rewrite Rg. rewrite Od;reflexivity.
 - split;[exact Me|]. symmetry. cbv beta. rewrite <-markers,<-(Eq Rr). reflexivity.
 }
 set (gl:=leanGap ka i d g) in *.
 destruct (series_walkT 8 ka gl d _ u _ R8 K SerT false (PK ka+7) d0
   ltac:(unfold PK;lia) C D1) as (d1 & w1 & obj & len & Step & Ph & I & Eq).
 change (lastSide false u) with b in Ph. rewrite Od in Ph |- *. cbn [phase_r entryR] in Ph |- *.
 assert (Gl:(3*p4 (upperP ka)<=Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Ex:expOK i (2+d) /\ (2^pK ka<=1280*Yq ka i (2+d))%Z).
   { exact (price_one o n Q L Count Gt Bad). }
   destruct Ex as (Ex & Price).
   pose proof (refused_token ka i d K ltac:(unfold d,twoExtra;lia) Ex Price) as Ct. rewrite cap_small in Ct.
   pose proof (Z.mul_div_le (tokJ ka (i+2) (d+2)-14) 3 ltac:(lia)) as Dv.
   assert (D0':(0<=(tokJ ka (i+2) (d+2)-14)/3)%Z) by (apply Z.div_pos;lia).
   pose proof (lin3e216_room.compare_p4 (PK ka+4) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
   replace (PK ka+4) with (S (S (S (S (PK ka))))) in U by lia. rewrite !lin3e213_train.fourS in U.
   unfold gl,leanGap. split;[rewrite Z2N.id by lia;lia|]. rewrite gap_res by lia. exact Rg. }
 destruct Gl as ((Gl0 & Gl1) & Gl2).
 pose proof (lin3e714_reserve.lift_reserve 8 (p4 (PK ka)) (p4 (upperP ka)) _ _ _ _ _ ltac:(lia) ltac:(lia) ltac:(lia)
   (lift_ok 8 (upperP ka) w1 R8 ltac:(unfold upperP,Pnx;lia)) Ph) as P9.
 assert (Wc:w1<=lin3e707_train.ceiling ka) by lia.
 pose proof (small_cost (P0K ka) w1 ltac:(lia) Wc) as Va.
 destruct (lin3f10_guard.end_r 9 (p4 (upperP ka)) K1 0 w1 d1 gl KE 1 (2+w1) ltac:(unfold lin3f10_guard.rOK;lia)
   ltac:(lia) ltac:(lia) ltac:(discriminate) P9 ltac:(lia) ltac:(lia) eq_refl) as (e & E4 & Me).
 rewrite Gl2 in Me.
 assert (E4':vobj d1 (lin3e51_sweepv.OA [] gl)=Some e) by exact E4.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (fullM_motion _ _ _ _ E4')) as Run.
 do 2 eexists. exists e,(2+w1),3.
 split;[exact Run|]. split;[lia|]. split;[reflexivity|]. split;[exact Me|].
 cbv beta. rewrite end_obj. exact (Eq Rr).
Qed.
Theorem met_pass_one_odd M o n Fb Q s0 m0 Rr src :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 let g:=(bigToken s0 m0-2)%N in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> b=false ->
 4<=u ->
 frontM M m Fb (rearRunsO o n k a d g Rr) src ->
 exists dst q c,src -[tm]->* dst /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ c=3 /\
  enteredM M m b q c Rr dst.
Proof.
 intros ka m k j d a u i g b Ev Lc L Count Gt Cd Bad Od U4 Fr.
 set (Qe:=fun e:sst=>exists q c,q+3=PK ka+7+u*(PK ka+3)+d /\ c=3 /\
     entryR 9 (p4 (upperP ka)) b q c e).
 assert (St:forall s,frontP m Fb s -> exists ob len e,StepM s ob len e /\ Qe e /\
   den (rearRunsO o n k a d g Rr) 0inf=ob (den Rr 0inf)).
 { intros s F0.
   destruct (pass_oneS_odd o n Fb Q s0 m0 Rr Ev Lc L Count Gt Cd Bad Od U4 s F0) as (obj & len & e & q & c & St & Eq & Cc & De & Dn).
   exists obj,len,e. split;[exact St|]. split;[exists q,c;exact (conj Eq (conj Cc De))|exact Dn]. }
 destruct (met_step M m (frontP m Fb) Qe _ (den Rr) src St Fr)
   as (dst & Run & (e & W & G & t & (q & c & Eq & Cc & De) & Rp & Ec & Mt)).
 exists dst,q,c. split;[exact Run|]. split;[exact Eq|]. split;[exact Cc|].
 exists e,W,G,t. exact (conj De (conj Rp (conj Ec Mt))).
Qed.
Theorem met_tail_entered_odd o n Fb Q Rr c :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka j d -> b=false ->
 4<=u ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst q c',c -[tm]->+ dst /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ c'=3 /\
  enteredM (lin3e395_band.initial_width m Fb) m b q c' Rr dst.
Proof.
 intros ka m k j d a u i b Ev Lc L Count F Bad Od U4 H.
 pose proof H as (Gt0 & _).
 destruct (lin3x75_tail.tail_oneO_any o n Fb Q Rr c L Count F Bad H) as (s & x & mid & Run1 & Gt & Cd & Tl).
 fold ka k d a in Tl.
 assert (Facts:firstIndex o k=i0K ka+a /\ 2*k+4<=cntA m o).
 { destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
   pose proof L as L'. apply correct_dateO in L'.
   unfold a,trailIndexO,pairBase,firstIndex,k,pairsO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (X & N).
 destruct (met_final_foldO o n Fb k a d _ Rr mid Ev Lc X N Tl) as (mid2 & Run2 & Fo).
 destruct (met_pass_frontO o n Fb k a d _ Rr mid2 Ev Lc Fo) as (mid3 & Run3 & Fr).
 destruct (met_pass_one_odd _ o n Fb Q s x Rr mid3 Ev Lc L Count Gt Cd Bad Od U4 Fr) as (dst & q & c' & Run4 & Sz & Rc & En).
 exists dst,q,c'. split;[|exact (conj Sz (conj Rc En))].
 exact (evstep_progress_trans _ _ _ _ Run1 (progress_evstep_trans _ _ _ _ Run2 (evstep_trans _ _ _ _ Run3 Run4))).
Qed.
