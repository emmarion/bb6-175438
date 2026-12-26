(* lin3xs6_z_v20_trail4: lin3v20_trail4 WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v20_trail4. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e108_l1s lin3e123_tg lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e395_band lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep lin3e96_ind lin3f01_enter lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead lin3f14_child lin3xs6_z_f14_child lin3f15_child lin3h94_fold lin3h94_tail lin3h96_series lin3h96_walk lin3xs6_z_h96_walk lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3r_rules lin3v16_word lin3xs6_z_v16_word.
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
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3f01_enter lin3e93_sweep.
From L3 Require Import lin3e331_unit lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3xs6_z_f14_child lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_tail lin3h94_fold lin3h96_walk lin3xs6_z_h96_walk lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3xs6_z_i39_walk lin3e51_wakef lin3e17_law lin3e93_sweep lin3f15_child lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead.
From L3 Require Import lin3v20_trail4.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem four_trailO o n Fb h a t w cr (Rr0:list run) :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in
 Nat.even m=true -> leftCountO o m=1 -> 7<=k ->
 seriesW k (L6K k) t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (finalPlanO o n h)) ->
 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 (256*(p4 (PK k)*p4 (PK k))<=Z.of_nat w<=2048*(p4 (PK k)*p4 (PK k)))%Z -> (Z.of_nat w mod 4=3)%Z ->
 rearPrice k cr -> lin3e105_skel.rN (N.of_nat cr-bneed (2*PK k+3))%N=3 ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  lin3xs6_z_e714_reserve.margin 9 (p4 (upperP k)) K1 0 (4*PK k+12+u*(PK k+3)+t) 3 e /\
  den (rearRunsO o n h a t (L6K k) (trainRuns (PK k) w (olderRuns k cr Rr0))) 0inf=obj (den Rr0 0inf).
Proof.
 intros k m u Ev Lc K7 Ser T1 Sm U4 (G1 & G2) G3 (Bc & Lo & Hi) Rs d0 [P D0].
 change (S m+2) with k in D0.
 assert (K:3<=k) by lia.
 set (O:=Rr0) in *. set (Rr:=olderRuns k cr O) in *.
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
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
 destruct (series_walkR 8 k (L6K k) t _ u _ R8 K Ser false (PK k+7) d0
   ltac:(lia) ltac:(lia) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 set (b:=lastSide false u) in *.
 destruct (gap_trainR 8 k b w1 xs (L6K k) d1 R8 K ltac:(lia) ltac:(destruct b;lia) Bx
   (proj1 (last_gap k K)) Lv) as (d4 & V4 & Af).
 set (q2:=w1+length xs+(if b then 0 else 1)) in *.
 set (c:=resM b xs (L6K k)) in *.
 assert (Cc:c=2 \/ c=4).
 { unfold c,resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
 assert (Q2:q2+3=PK k+7+u*(PK k+3)+t) by (unfold q2;destruct b;lia).
 assert (C2:q2+PK k+1<=lin3e707_train.ceiling k) by lia.
 pose proof (small_cost (P0K k) (q2+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C2;lia)) as Sc.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (S4:(p4 (sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
 { unfold sizeM,PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by lia.
   rewrite !p4_addZ. reflexivity. }
 pose proof (compare_p4 (sizeM k) (upperP k) ltac:(unfold sizeM,PEof,upperP,Pnx;lia)) as Us.
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;lia).
 destruct (dead_liftR 8 k b q2 c (N.of_nat w) (p4 (upperP k)) d4 R8 R9 K ltac:(lia) C2 Cc Y64
   (lift_ok 8 (upperP k) (q2+PK k) R8 ltac:(unfold upperP,Pnx;lia))
   ltac:(rewrite nat_N_Z;lia) Af) as (e5 & E5 & Me).
 assert (Wr:lin3e105_skel.rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN.
   assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact G3). lia. }
 rewrite Wr in Me.
 set (qq:=q2+PK k+(if b then 2 else 3)) in *.
 set (p:=2*PK k+3) in *.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Lim:2*lin3e707_train.ceiling k<=lin3e714_train.limit (upperP k)).
 { unfold lin3e707_train.ceiling,lin3e714_train.limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. lia. }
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
 - replace (4*PK k+12+u*(PK k+3)+t) with (qq+p+(if b then 3 else 2)) by (unfold qq,p;destruct b;lia).
   exact Mf.
 - symmetry. cbv beta. rewrite <-(older_item k cr O). fold Rr. rewrite <-(dead_render k w Rr),<-markers,<-(Eq (trainRuns (PK k) w Rr)).
   reflexivity.
Qed.
Theorem four_exitO o n Fb h a t w cr (Rr0:list run) src :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in
 Nat.even m=true -> leftCountO o m=1 -> 7<=k ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 seriesW k (L6K k) t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (finalPlanO o n h)) ->
 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 (256*(p4 (PK k)*p4 (PK k))<=Z.of_nat w<=2048*(p4 (PK k)*p4 (PK k)))%Z -> (Z.of_nat w mod 4=3)%Z ->
 rearPrice k cr -> lin3e105_skel.rN (N.of_nat cr-bneed (2*PK k+3))%N=3 ->
 tailAtO o n (Lres m Fb) h a t (L6K k) (trainRuns (PK k) w (olderRuns k cr Rr0)) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_i44_pass.enteredM (lin3e395_band.initial_width m Fb) m true (4*PK k+12+u*(PK k+3)+t) 3 Rr0 dst.
Proof.
 intros k m u Ev One K7 Xa N0 Ser T1 Sm U4 G12 G3 RP Rs At.
 destruct (met_final_foldO o n Fb h a t _ _ src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO o n Fb h a t _ _ c2 Ev One F) as (mid & R3 & Fr).
 set (Qe:=fun e:sst=>lin3xs6_z_i39_walk.entryR 9 (p4 (upperP (S m+2))) true (4*PK k+12+u*(PK k+3)+t) 3 e).
 assert (St:forall s0,frontP m Fb s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO o n h a t (L6K k) (trainRuns (PK k) w (olderRuns k cr Rr0))) 0inf=ob (den Rr0 0inf)).
 { intros s0 F0. exact (four_trailO o n Fb h a t w cr Rr0 Ev One K7 Ser T1 Sm U4 G12 G3 RP Rs s0 F0). }
 destruct (met_step _ m (frontP m Fb) Qe _ (den Rr0) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
