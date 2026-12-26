(* lin3xs6_z_x07_ffold: lin3x07_ffold WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x07_ffold. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e108_l1s lin3e137_cnt lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e395_band lin3e707_token lin3e707_train lin3e709_walk lin3e93_sweep lin3e96_ind lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3f14_child lin3xs6_z_f14_child lin3h94_fold lin3h94_tail lin3h96_series lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3r_rules.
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
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3e93_sweep.
From L3 Require Import lin3e331_unit lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3e216_room lin3f14_child lin3xs6_z_f14_child lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3xs6_z_i39_walk lin3e93_sweep lin3h94_tail.
From L3 Require Import lin3x07_ffold.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem fold_enteredO o n Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=turnsLeftO o m h in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 seriesW k g t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (finalPlanO o n h)) ->
 2*t+2*u<=cntA m o+2 -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 4<=u -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAtO o n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe+3=PK k+7+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3xs6_z_i44_pass.enteredM (lin3e395_band.initial_width m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev One Ser Sm Xa N0 U4 Pay Cap At.
 destruct (met_final_foldO o n Fb h a t g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO o n Fb h a t g R c2 Ev One F) as (mid & R3 & Fr).
 set (Qe:=fun e:sst=>exists qe c,qe+3=PK k+7+u*(PK k+3)+t /\
   (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
   (b=false -> c=lin3e105_skel.rN g) /\ (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
   lin3xs6_z_i39_walk.entryR 9 (p4 (upperP (S m+2))) b qe c e).
 assert (St:forall s0,frontP m Fb s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO o n h a t g R) 0inf=ob (den R 0inf)).
 { intros d0 [P D0].
   change (S m+2) with k in D0.
   assert (K:3<=k) by (unfold k,level;lia).
   pose proof (count_smallO o n) as Cs. fold m k in Cs.
   assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,One;reflexivity).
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
   destruct (series_walkR 8 k g t _ u _ R8 K Ser false (PK k+7) d0
     ltac:(lia) ltac:(lia) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
   change (lastSide false u) with b in Lv,I.
   assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
   { apply compare_p4. unfold upperP,Pnx. lia. }
   pose proof (proj1 (proj1 (last_gap k K))) as Glo.
   assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
   destruct (gap_entryR 8 k b w1 xs g (p4 (upperP k)) d1 R8 R9 K ltac:(lia) ltac:(destruct b;lia) Bx Up
     (lift_ok 8 (upperP k) w1 R8 ltac:(lia))
     ltac:(lia) Lv) as (e1 & V4 & Me).
   pose proof (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V4)) as Run.
   do 2 eexists. exists e1. split;[exact Run|]. split.
   - exists (w1+length xs+(if b then 0 else 1)),(resE b xs g).
     split;[destruct b;lia|]. split;[destruct b;lia|].
     split;[unfold resE;destruct b;[discriminate|reflexivity]|].
     split;[unfold resE;destruct b;[destruct xs|];auto|].
     change (S m+2) with k. exact Me.
   - symmetry. cbv beta. rewrite <-markers,<-(Eq R). reflexivity. }
 destruct (met_step _ m (frontP m Fb) Qe _ (den R) mid St Fr) as (dst & R4 & (e & W & G & t' & (qe & c & Sz & Qb & Cf & Cc & Me) & Rp & Ec & Mt)).
 exists dst,qe,c.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|].
 split;[exact Sz|]. split;[exact Qb|]. split;[exact Cf|]. split;[exact Cc|].
 exists e,W,G,t'. exact (conj Me (conj Rp (conj Ec Mt))).
Qed.
