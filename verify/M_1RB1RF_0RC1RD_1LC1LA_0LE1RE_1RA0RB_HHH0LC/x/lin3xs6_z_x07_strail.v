(* lin3xs6_z_x07_strail: lin3x07_strail WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x07_strail. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e108_l1s lin3e126_foldz lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e395_band lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e77_real lin3e93_sweep lin3e96_ind lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3f14_child lin3xs6_z_f14_child lin3h94_fold lin3h94_tail lin3h96_series lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i39_walk lin3xs6_z_i39_walk lin3m2_ahalf lin3r_rules lin3v07_marg lin3xs6_z_v07_marg lin3v07_mpass.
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
From L3 Require Import lin3x07_strail.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
Theorem short_trailO o n Fb h a t g cr R Rr :
 let ka:=level n in let m:=S n in let u:=turnsLeftO o m h in let p:=2*PK ka+2 in
 Nat.even m=true -> leftCountO o m=1 -> 3<=ka ->
 seriesW ka g t (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) t g [] (finalPlanO o n h)) ->
 2<=t -> 2*t+2*u<=cntA m o+4 -> 4<=u -> Nat.even u=true ->
 (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> Nat.even (lin3e105_skel.rN g)=true ->
 bchkG p cr=true -> (p4 (upperP ka)<=Z.of_N (cr-bneedG p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=fzB p ([S0]^^(N.to_nat cr) *> den Rr 0inf) ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  margin 9 (p4 (upperP ka)) K1 0 (3*PK ka+8+u*(PK ka+3)+t) (lin3e105_skel.rN (cr-bneedG p)) e /\
  den (rearRunsO o n h a t g R) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m u p Ev Lc K Ser T2 Sm U4 Ue Pay Cap Res Bc (Clo & Chi) HR d0 [P D0].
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
 destruct (series_walkR 8 ka g t _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(lia) ltac:(lia) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with (Nat.even u) in Lv,I. rewrite Ue in Lv,I.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 pose proof (proj1 (proj1 (last_gap ka K))) as Glo.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 destruct (gap_entryR 8 ka true w1 xs g (p4 (upperP ka)) d1 R8 R9 K ltac:(lia) ltac:(lia) Bx Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:(lia))
   ltac:(lia) Lv) as (e1 & V4 & Me).
 set (qe:=w1+length xs+0) in *.
 assert (Qe:qe+3=PK ka+7+u*(PK ka+3)+t) by (unfold qe;lia).
 set (c:=resE true xs g) in *.
 assert (R4:lin3e105_skel.rN g<4) by (unfold lin3e105_skel.rN;lia).
 assert (Hc:(c=0 \/ c=2 \/ c=4) /\ margin 9 (p4 (upperP ka)) K1 0 qe c e1).
 { split;[|exact Me]. unfold c,resE.
   destruct (lin3e105_skel.rN g) as [|[|[|[|x]]]];try discriminate Res;try lia;destruct xs;cbn;lia. }
 destruct Hc as (Cc & Mc).
 assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. nia. }
 assert (Qc:qe+p+1<=(4*P0K ka+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. nia. }
 pose proof (small_cost (P0K ka) qe ltac:(lia) ltac:(lia)) as V0.
 pose proof (small_cost (P0K ka) (qe+p) ltac:(lia) ltac:(lia)) as V1.
 pose proof (LpN_Z (p-1)) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K ka) (p-1) ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 (p-1) (upperP ka) ltac:(unfold p;lia)) as Cu.
 destruct (short_word 9 (upperP ka) p 0 qe c e1 cr
   ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
   ltac:(lia) ltac:(lia) Bc ltac:(lia) Cc Mc) as (e & E & Mf).
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (short_motion _ _ _ _ E))) as Run.
 do 2 eexists. exists e.
 split;[exact Run|]. split.
 - replace (3*PK ka+8+u*(PK ka+3)+t) with (qe+p+2) by (unfold p;lia). exact Mf.
 - symmetry. cbv beta. rewrite <-HR,<-markers,<-(Eq R). reflexivity.
Qed.
Theorem short_exitO o n Fb h a t g rest R (Rr:list run) src :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in let p:=2*PK k+2 in
 Nat.even m=true -> leftCountO o m=1 -> 3<=k ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 seriesW k g t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (finalPlanO o n h)) ->
 2<=t -> 2*t+2*u<=cntA m o+4 -> 4<=u -> Nat.even u=true ->
 (L6K k<=g)%N -> lin3v07_mpass.shortPrice k g rest -> rN (N.of_nat rest-bneedG p)=3 ->
 den R 0inf=WOv (2*PK k+3) *> [S0]^^rest *> den Rr 0inf ->
 tailAtO o n (Lres m Fb) h a t g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m Fb) m
   (margin 9 (p4 (upperP k)) K1 0 (3*PK k+8+u*(PK k+3)+t) 3) (den Rr) dst.
Proof.
 intros k m u p Ev One K Xa N0 Ser T2 Sm U4 Ue Pay (Rg & Cg & Bc & Cr) Rs H At.
 fold p in Bc,Cr.
 destruct (met_final_foldO o n Fb h a t _ _ src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO o n Fb h a t _ _ c2 Ev One F) as (mid & R3 & Fr).
 assert (HI:den R 0inf=fzB p ([S0]^^(N.to_nat (N.of_nat rest)) *> den Rr 0inf)).
 { rewrite H,Nat2N.id. replace (2*PK k+3) with (S p) by (unfold p;lia).
   apply lin3e77_real.WOv_fzB. unfold p. lia. }
 set (Qe:=fun e:sst=>margin 9 (p4 (upperP k)) K1 0 (3*PK k+8+u*(PK k+3)+t) 3 e).
 assert (St:forall s0,frontP m Fb s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO o n h a t g R) 0inf=ob (den Rr 0inf)).
 { intros s0 F0. unfold Qe.
   pose proof (short_trailO o n Fb h a t g (N.of_nat rest) R Rr Ev One K Ser T2 Sm U4 Ue Pay Cg Rg Bc Cr HI s0 F0) as T.
   cbv zeta in T. fold k in T. fold p in T. rewrite Rs in T. exact T. }
 destruct (met_step _ m (frontP m Fb) Qe _ (den Rr) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
