(* lin3xs6_z_v21_fold4: lin3v21_fold4 WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v21_fold4. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3d25_train lin3e105_skel lin3e108_l1s lin3e123_tg lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e395_band lin3e51_sweepv lin3e699_guard lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e709_stage lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f10_stage lin3xs6_z_f10_stage lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead lin3f14_child lin3xs6_z_f14_child lin3f14_gap lin3f15_child lin3f16_price lin3h94_fold lin3h96_series lin3h96_walk lin3xs6_z_h96_walk lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i16_three lin3xs6_z_i16_three lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3r_rules lin3v09_site lin3v16_word lin3xs6_z_v16_word lin3v21_fser lin3v21_tight lin3v21_walk lin3xs6_z_v21_walk.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d25_train lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e331_unit lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3xs6_z_f14_child lin3f10_stage lin3xs6_z_f10_stage lin3e709_stage lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3h96_walk lin3xs6_z_h96_walk lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3xs6_z_i39_walk lin3e17_law lin3e93_sweep lin3f14_gap lin3f15_child lin3f16_price lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead lin3f01_site lin3e787_stop lin3v09_site lin3v21_tight lin3v21_fser lin3v21_walk lin3xs6_z_v21_walk.
From L3 Require Import lin3v21_fold4.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem four_trailS_lean n q rear Fb h a t g R :
 let k:=level n in let m:=S n in let u:=turnsLeft m h in
 Nat.even m=true -> leftCount m=1 -> 7<=k ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> roomGuard n q CrossFour ->
 (p4 (P0K k)<=Z.of_N (leanGap k (i0K k+(a-2)) t g))%Z ->
 4<=u ->
 tailData n q rear CrossFour h a t g R ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  lin3xs6_z_e714_reserve.margin 9 (p4 (upperP k)) K1 0 (4*PK k+12+u*(PK k+3)+t) 3 e /\
  den (rearRunsO false n h a t g R) 0inf=obj (den (trailRuns (previousGaps k q) rear) 0inf).
Proof.
 intros k m u Ev Lc K7 Room Room2 Last Stop Gd Lr U4 TD d0 [P D0].
 change (S m+2) with k in D0.
 assert (K:3<=k) by lia.
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 set (j:=firstIndex false (18+4*q)) in *. set (d:=3+2*(q+2)) in *.
 pose proof (stop_exact k q K7 Last) as St. rewrite Stop in St.
 destruct St as (_ & Pay2 & Three & _).
 replace (20+8*(q+2)) with j in Pay2,Three by (unfold j,firstIndex,origin;lia).
 fold d in Pay2,Three.
 destruct (cycle_band k j d K Pay2 Three) as ((G1 & G2) & G3).
 destruct (rear_price k q s mm K7 Last (proj1 Room) Stop CD) as ((Bc & Lo & Hi) & Rs).
 cbv zeta in Bc,Lo,Hi,Rs. fold j d in Bc,Lo,Hi,Rs.
 set (w:=produced k j d) in *.
 set (cr:=cycleRear k j d (lowerGap k j d (bigToken s mm))) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 set (Rr:=olderRuns k cr O) in *.
 assert (Hg':g=L6K k) by (rewrite Hg;apply six_gap).
 assert (Pay:(L6K k<=g)%N) by (rewrite Hg';lia).
 destruct (four_series_any n q rear h a t g R Room Room2 Stop Gd TD Pay) as (Ser & T1 & Sm).
 fold k m u in Ser,Sm.
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K k) by lia. assert (Tb:t<=P0K k) by lia.
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (S4:(p4 (sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
 { unfold sizeM,PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by lia.
   rewrite !p4_addZ. reflexivity. }
 pose proof (compare_p4 (sizeM k) (upperP k) ltac:(unfold sizeM,PEof,upperP,Pnx;lia)) as Us.
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;lia).
 assert (Wr:lin3e105_skel.rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN.
   assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact G3). lia. }
 set (p:=2*PK k+3) in *.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Lim:2*lin3e707_train.ceiling k<=lin3e714_train.limit (upperP k)).
 { unfold lin3e707_train.ceiling,lin3e714_train.limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. lia. }
 destruct Ser as [Ser|(Ser & T14)].
 -
   destruct (series_walkR 8 k g t _ u _ R8 K Ser false (PK k+7) d0
     ltac:(lia) ltac:(lia) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
   set (b:=lastSide false u) in *.
   clear Hg. subst g.
   destruct (gap_trainR 8 k b w1 xs (L6K k) d1 R8 K ltac:(lia) ltac:(destruct b;lia) Bx
     (proj1 (last_gap k K)) Lv) as (d4 & V4 & Af).
   set (q2:=w1+length xs+(if b then 0 else 1)) in *.
   set (c:=resM b xs (L6K k)) in *.
   assert (Cc:c=2 \/ c=4).
   { unfold c,resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
   assert (Q2:q2+3=PK k+7+u*(PK k+3)+t) by (unfold q2;destruct b;lia).
   assert (C2:q2+PK k+1<=lin3e707_train.ceiling k) by lia.
   pose proof (small_cost (P0K k) (q2+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C2;lia)) as Sc.
   destruct (dead_liftR 8 k b q2 c (N.of_nat w) (p4 (upperP k)) d4 R8 R9 K ltac:(lia) C2 Cc Y64
     (lift_ok 8 (upperP k) (q2+PK k) R8 ltac:(unfold upperP,Pnx;lia))
     ltac:(rewrite nat_N_Z;lia) Af) as (e5 & E5 & Me).
   rewrite Wr in Me.
   set (qq:=q2+PK k+(if b then 2 else 3)) in *.
   assert (Qc2:qq+p+1<=(4*P0K k+16)^2).
   { rewrite Nat.pow_2_r. unfold qq,p. rewrite PKe in *. destruct b;lia. }
   assert (Q66:66<=qq) by (unfold qq;destruct b;lia).
   pose proof (small_cost (P0K k) qq ltac:(lia) ltac:(lia)) as V0.
   pose proof (small_cost (P0K k) (qq+p) ltac:(lia) ltac:(lia)) as V1.
   pose proof (small_cost (P0K k) (qq+p+1) ltac:(lia) ltac:(lia)) as V2.
   pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
   pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
   destruct (lin3xs6_z_v16_word.frozen_dead 9 (upperP k) (PK k) b qq e5 (N.of_nat cr)
     ltac:(unfold rOK;lia) ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;rewrite Nat.pow_2_r in Qc2;lia)
     ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia)
     ltac:(unfold deadR in Me;destruct b;exact Me)) as (e & E & Mf).
   fold p in Mf. rewrite Rs in Mf.
   pose proof (StepM_trans _ _ _ _ _ _ _ Step
     (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4)
     (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E5) (vitemVM_ok _ _ _ E)))) as Run.
   do 2 eexists. exists e.
   split;[exact Run|]. split.
   + replace (4*PK k+12+u*(PK k+3)+t) with (qq+p+(if b then 3 else 2)) by (unfold qq,p;destruct b;lia).
     exact Mf.
   + symmetry. cbv beta. rewrite <-(older_item k cr O). fold Rr. rewrite <-(dead_render k w Rr),<-markers,<-(Eq (trainRuns (PK k) w Rr)).
     rewrite <-HR. reflexivity.
 -
   destruct (series_walkT 8 k _ t _ u _ R8 K Ser false (PK k+7) d0 ltac:(lia) ltac:(lia) D1)
     as (d1 & w1 & obj & len & Step & Ph & I & Eq).
   set (b:=lastSide false u) in *.
   destruct (last_gap k K) as ((Gb1 & Gb2) & Gr).
   clear Hg. subst g.
   set (i:=i0K k+(a-2)) in *.
   set (gl:=leanGap k i t (L6K k)) in *.
   assert (Gl:(Z.of_N gl<=Z.of_N (L6K k))%Z /\ lin3e105_skel.rN gl=2).
   { assert (Pg:(0<Z.of_N gl)%Z) by lia.
     unfold gl,leanGap in Pg |- *.
     pose proof (Z.mul_div_le (tokJ k (i+2) (t+2)-14) 3 ltac:(lia)) as Dv.
     assert (D0':(0<=(tokJ k (i+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;lia).
     split;[lia|]. rewrite gap_res by lia. exact Gr. }
   destruct Gl as (Gl1 & Gl2).
   assert (Cw:w1+PK k+p+8<=lin3e707_train.ceiling k) by (unfold p;lia).
   pose proof (small_cost (P0K k) w1 ltac:(lia) ltac:(unfold lin3e707_train.ceiling in Cw;lia)) as Sw.
   pose proof (small_cost (P0K k) (w1+PK k+2) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in Cw;lia)) as Sc.
   set (qq:=w1+PK k+5) in *.
   assert (Dead:exists d2 d5,vend d1 true gl=Some d2 /\
     vobj d2 (view k (OFull (N.of_nat w,[])))=Some d5 /\
     margin 9 (p4 (upperP k)) KV 1 qq 3 d5).
   { destruct b;cbn [phase_r] in Ph.
     - destruct (end_r 8 (p4 (PK k)) KE 1 w1 d1 gl KV 1 (3+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate)
         Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (dead_liftV 8 k (3+w1) (N.of_nat w) (p4 (upperP k)) d2 R8 R9 K ltac:(lia) ltac:(lia) Y64
         (lift_ok 8 (upperP k) (3+w1+(PK k-1)) R8 ltac:(unfold upperP,Pnx;lia))
         ltac:(replace (3+w1+(PK k-1)) with (w1+PK k+2) by lia;rewrite nat_N_Z;lia) M2) as (d5 & E5 & Me).
       exists d2,d5. split;[exact E2|]. split;[exact E5|].
       rewrite Wr in Me. unfold deadR in Me. replace qq with (3+w1+PK k+2) by (unfold qq;lia). exact Me.
     - destruct (end_r 8 (p4 (PK k)) K1 0 w1 d1 gl KE 1 (2+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate)
         Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (dead_liftR 8 k false (2+w1) 2 (N.of_nat w) (p4 (upperP k)) d2 R8 R9 K ltac:(lia) ltac:(lia)
         (or_introl eq_refl) Y64
         (lift_ok 8 (upperP k) (2+w1+PK k) R8 ltac:(unfold upperP,Pnx;lia))
         ltac:(replace (2+w1+PK k) with (w1+PK k+2) by lia;rewrite nat_N_Z;lia) M2) as (d5 & E5 & Me).
       exists d2,d5. split;[exact E2|]. split;[exact E5|].
       rewrite Wr in Me. unfold deadR in Me. replace qq with (2+w1+PK k+3) by (unfold qq;lia). exact Me. }
   destruct Dead as (d2 & d5 & E2 & E5 & Me).
   assert (Qc2:qq+p+1<=(4*P0K k+16)^2).
   { rewrite Nat.pow_2_r. unfold qq,p. rewrite PKe in *. lia. }
   assert (Q66:66<=qq) by (unfold qq;lia).
   pose proof (small_cost (P0K k) qq ltac:(lia) ltac:(lia)) as V0.
   pose proof (small_cost (P0K k) (qq+p) ltac:(lia) ltac:(lia)) as V1.
   pose proof (small_cost (P0K k) (qq+p+1) ltac:(lia) ltac:(lia)) as V2.
   pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
   pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
   destruct (lin3xs6_z_v16_word.frozen_dead 9 (upperP k) (PK k) false qq d5 (N.of_nat cr)
     ltac:(unfold rOK;lia) ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;rewrite Nat.pow_2_r in Qc2;lia)
     ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) Me) as (e & E & Mf).
   fold p in Mf. rewrite Rs in Mf.
   assert (E2':vobj d1 (lin3e51_sweepv.OA [] gl)=Some d2) by exact E2.
   pose proof (StepM_trans _ _ _ _ _ _ _ Step
     (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E2')
     (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E5) (vitemVM_ok _ _ _ E)))) as Run.
   do 2 eexists. exists e.
   split;[exact Run|]. split.
   + replace (4*PK k+12+u*(PK k+3)+t) with (qq+p+2) by (unfold qq,p;lia).
     exact Mf.
   + symmetry. cbv beta. rewrite <-(older_item k cr O). fold Rr. rewrite <-(dead_render k w Rr).
     cbn [lin3e51_sweepv.objsV map lin3d25_train.trainR].
     rewrite <-(Eq (trainRuns (PK k) w Rr)).
     rewrite <-HR. reflexivity.
Qed.
Theorem four_exit_fold_lean n q rear src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (18+4*q+3) in
 k mod 4=3 -> 7<=k -> lastTurn k=q -> chooseStop k q=CrossFour -> roomGuard n q CrossFour ->
 (p4 (P0K k)<=Z.of_N (leanGap k (i0K k+(trailIndex k (18+4*q+3)-2)) (S (S (3+2*(q+2)))) (L6K k)))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_i44_pass.enteredM (lin3e395_band.initial_width m (Fb1R m)) m true
   (4*PK k+12+u*(PK k+3)+S (S (3+2*(q+2)))) 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k u K4 K7 Last Stop Gd Lr Room Room2 U4 (h & a & t & g & R & TD & Pay & At). subst u.
 destruct (lin3i16_three.three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct (index_facts k (18+4*q) 3 I0) as (_ & A4 & Xa & _ & _).
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & _).
 replace (18+4*q+3) with h in * by lia.
 assert (N0:2*h+4<=cntA m false) by lia.
 rewrite <-Ea in Xa.
 destruct (met_final_foldO false n (Fb1R m) h a t g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a t g R c2 Ev One F) as (mid & R3 & Fr).
 set (O:=trailRuns (previousGaps k q) rear) in *.
 set (Qe:=fun e:sst=>lin3xs6_z_i39_walk.entryR 9 (p4 (upperP (S m+2))) true (4*PK k+12+turnsLeft m h*(PK k+3)+S (S (3+2*(q+2)))) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a t g R) 0inf=ob (den O 0inf)).
 { intros s0 F0. unfold Qe,lin3xs6_z_i39_walk.entryR. change (S m+2) with k. rewrite <-Ht.
   refine (four_trailS_lean n q rear (Fb1R m) h a t g R Ev One K7 Room Room2 Last Stop Gd _ U4 TD s0 F0).
   rewrite Ea,Ht,Hg,lin3f12_gap.six_gap. exact Lr. }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
