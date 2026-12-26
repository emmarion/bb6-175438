(* lin3xs6_z_xh4_strail: lin3xh4_strail WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xh4_strail. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e108_l1s lin3e126_foldz lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e395_band lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e77_real lin3e93_sweep lin3e96_ind lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3f14_child lin3xs6_z_f14_child lin3h94_fold lin3h94_tail lin3h96_series lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i39_walk lin3xs6_z_i39_walk lin3m2_ahalf lin3r_rules lin3v07_marg lin3xs6_z_v07_marg lin3v07_mpass.
From L3 Require lin3d25_train lin3v07_zero lin3xs6_z_v07_zero lin3e20_zone lin3xh4_ssite.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3m2_ahalf lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3e93_sweep.
From L3 Require Import lin3e331_unit lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3e213_train lin3e216_room lin3f14_child lin3xs6_z_f14_child lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3i03_walk lin3xs6_z_i03_walk lin3i39_walk lin3xs6_z_i39_walk lin3e51_wakef lin3e17_law lin3e93_sweep lin3e126_foldz lin3v07_marg lin3xs6_z_v07_marg lin3i03_fold lin3i03_lead lin3i03_meter lin3h94_tail lin3h94_fold.
From L3 Require Import lin3xh4_strail.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
Theorem short_trailO2 o n Fb h a t v g rest R Rr :
 let ka:=level n in let m:=S n in let u:=turnsLeftO o m h in
 Nat.even m=true -> leftCountO o m=1 -> 3<=ka ->
 seriesW ka v t (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) t v [] (finalPlanO o n h)) ->
 2<=t -> 2*t+2*u<=cntA m o+4 -> 4<=u ->
 broad ka v -> (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z -> rN g=0 ->
 lin3xh4_ssite.wordPrice ka rest ->
 den R 0inf=WOv (2*PK ka+3) *> [S0]^^rest *> den Rr 0inf ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  margin 9 (p4 (upperP ka)) K1 0 (3*PK ka+endPar (Nat.even u)+u*(PK ka+3)+t) 3 e /\
  den (rearRunsO o n h a t v (trailRuns [g] R)) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m u Ev Lc K Ser T2 Sm U4 Bv Bg Res Wp HR d0 [P D0].
 unfold lin3xh4_ssite.wordPrice in Wp. cbv zeta in Wp. set (p:=2*PK ka+2) in *. set (cr:=N.of_nat rest) in *.
 destruct Wp as (Bc & (Clo & Chi) & C3 & Oc & (Olo & Ohi) & O3).
 assert (HF:den R 0inf=fzB p ([S0]^^(N.to_nat cr) *> den Rr 0inf)).
 { rewrite HR. unfold cr. rewrite Nat2N.id. replace (2*PK ka+3) with (S p) by (unfold p;lia).
   apply lin3e77_real.WOv_fzB. unfold p. lia. }
 clear HR.
 change (S m+2) with ka in D0.
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:t<=P0K ka) by lia.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (Mu:u*(PK ka+3)<=P0K ka*(2*P0K ka+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K ka<=P0K ka*P0K ka) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K ka*(2*P0K ka+5)=2*(P0K ka*P0K ka)+5*P0K ka) by lia.
 assert (Mu4:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka v t _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(lia) ltac:(lia) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with (Nat.even u) in Lv,I.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Bx2:Forall (broad ka) (xs++[v])) by (apply Forall_app;split;[exact Bx|constructor;[exact Bv|constructor]]).
 assert (Lx:length (xs++[v])=length xs+1) by (rewrite length_app;reflexivity).
 destruct (gap_entryR 8 ka (Nat.even u) w1 (xs++[v]) g (p4 (upperP ka)) d1 R8 R9 K ltac:(lia) ltac:(rewrite Lx;destruct (Nat.even u);lia) Bx2 Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:(lia)) Bg Lv) as (e1 & V4 & Me).
 rewrite Lx in Me.
 assert (Eo:forall ob,(forall r,ob r=fzB p ([S0]^^(N.to_nat cr) *> r)) ->
   den (rearRunsO o n h a t v (trailRuns [g] R)) 0inf=obj (lin3d25_train.trainR (map N.to_nat ((xs++[v])++[g])) (ob (den Rr 0inf)))).
 { intros ob Ho. rewrite Ho,<-HF,<-markers,trailR_app. unfold rearRunsO. cbv zeta. fold ka.
   rewrite (Eq (trailRuns [g] R)),trailRuns_den. reflexivity. }
 pose proof (compare_p4 (P0K ka) (p-1) ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 (p-1) (upperP ka) ltac:(unfold p;lia)) as Cu.
 pose proof (compare_p4 (P0K ka) p ltac:(unfold p;lia)) as Cp2.
 pose proof (compare_p4 p (upperP ka) ltac:(unfold p;lia)) as Cu2.
 pose proof (LpN_Z (p-1)) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (LpN_Z p) as Lz2. rewrite <-p4_eq,fourS in Lz2.
 destruct (Nat.even u) eqn:Ue.
 - set (qe:=w1+(length xs+1)+0) in *.
   assert (Qe:qe+2=PK ka+7+u*(PK ka+3)+t) by (unfold qe;lia).
   assert (Mc:margin 9 (p4 (upperP ka)) K1 0 qe 0 e1).
   { unfold entryR,resE in Me. rewrite Res in Me. destruct xs;exact Me. }
   destruct (end_room (P0K ka) (u*(PK ka+3)) qe Mu ltac:(clear - Qe Tb PKe;lia)) as (Qc & Lim0). rewrite <-PKe in Qc,Lim0. fold p in Qc,Lim0.
   assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)) by (unfold lin3e714_train.limit;rewrite UPe;exact Lim0).
   pose proof (small_cost (P0K ka) qe ltac:(lia) ltac:(lia)) as V0.
   pose proof (small_cost (P0K ka) (qe+p) ltac:(lia) ltac:(lia)) as V1.
   destruct (short_word 9 (upperP ka) p 0 qe 0 e1 cr
     ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
     ltac:(lia) ltac:(lia) Bc ltac:(lia) (or_introl eq_refl) Mc) as (e & E & Mf).
   do 2 eexists. exists e. split.
   + exact (StepM_trans _ _ _ _ _ _ _ Step (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (short_motion _ _ _ _ E))).
   + split;[|exact (Eo (fun r=>fzB p ([S0]^^(N.to_nat cr) *> r)) (fun r=>eq_refl))].
     rewrite C3 in Mf. cbn [endPar].
     replace (3*PK ka+9+u*(PK ka+3)+t) with (qe+p+2) by (unfold p;lia). exact Mf.
 - set (qe:=w1+(length xs+1)+1) in *.
   assert (Qe:qe+2=PK ka+7+u*(PK ka+3)+t) by (unfold qe;lia).
   assert (Mc:margin 9 (p4 (upperP ka)) KE 1 qe 0 e1).
   { unfold entryR,resE in Me. rewrite Res in Me. exact Me. }
   destruct (end_room (P0K ka) (u*(PK ka+3)) qe Mu ltac:(clear - Qe Tb PKe;lia)) as (Qc & Lim0). rewrite <-PKe in Qc,Lim0. fold p in Qc,Lim0.
   assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)) by (unfold lin3e714_train.limit;rewrite UPe;exact Lim0).
   pose proof (small_cost (P0K ka) qe ltac:(lia) ltac:(lia)) as V0.
   pose proof (small_cost (P0K ka) (qe+p+1) ltac:(lia) ltac:(lia)) as V2.
   destruct (lin3xs6_z_v07_zero.zero_word 9 (upperP ka) p qe e1 cr
     ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
     ltac:(lia) ltac:(lia) Oc ltac:(lia) Mc) as (e & E & Mf).
   do 2 eexists. exists e. split.
   + exact (StepM_trans _ _ _ _ _ _ _ Step (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (lin3v07_zero.zero_motion _ _ _ _ E))).
   + split;[|exact (Eo (fun r=>fzB p ([S0]^^(N.to_nat cr) *> r)) (fun r=>eq_refl))].
     rewrite O3 in Mf. cbn [endPar].
     replace (3*PK ka+10+u*(PK ka+3)+t) with (qe+p+3) by (unfold p;lia). exact Mf.
Qed.
Theorem short_exitO2 o n Fb h a t v g rest R (Rr:list run) src :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in
 Nat.even m=true -> leftCountO o m=1 -> 3<=k ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 seriesW k v t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t v [] (finalPlanO o n h)) ->
 2<=t -> 2*t+2*u<=cntA m o+4 -> 4<=u ->
 broad k v -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 ->
 lin3xh4_ssite.wordPrice k rest ->
 den R 0inf=WOv (2*PK k+3) *> [S0]^^rest *> den Rr 0inf ->
 tailAtO o n (Lres m Fb) h a t v (trailRuns [g] R) src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m Fb) m
   (margin 9 (p4 (upperP k)) K1 0 (3*PK k+endPar (Nat.even u)+u*(PK k+3)+t) 3) (den Rr) dst.
Proof.
 intros k m u Ev One K Xa N0 Ser T2 Sm U4 Bv Bg Rg Wp H At.
 destruct (met_final_foldO o n Fb h a t _ _ src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO o n Fb h a t _ _ c2 Ev One F) as (mid & R3 & Fr).
 set (Qe:=fun e:sst=>margin 9 (p4 (upperP k)) K1 0 (3*PK k+endPar (Nat.even u)+u*(PK k+3)+t) 3 e).
 assert (St:forall s0,frontP m Fb s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO o n h a t v (trailRuns [g] R)) 0inf=ob (den Rr 0inf)).
 { intros s0 F0. unfold Qe.
   exact (short_trailO2 o n Fb h a t v g rest R Rr Ev One K Ser T2 Sm U4 Bv Bg Rg Wp H s0 F0). }
 destruct (met_step _ m (frontP m Fb) Qe _ (den Rr) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
