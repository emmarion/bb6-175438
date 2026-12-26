(* lin3xs6_z_xm9_trail: lin3xm9_trail WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xm9_trail. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3xm9_core lin3xs6_z_xm9_core lin3e221_blocks lin3e227_relay lin3h05_origin lin3e105_skel lin3e709_stage lin3f10_stage lin3xs6_z_f10_stage lin3d25_train lin3e51_sweepv lin3v21_fser lin3v21_tight lin3v21_walk lin3xs6_z_v21_walk lin3b2_rle lin3e105_skel lin3e108_l1s lin3e123_tg lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e395_band lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep lin3e96_ind lin3f01_enter lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead lin3f14_child lin3xs6_z_f14_child lin3f15_child lin3h94_fold lin3h94_tail lin3h96_series lin3h96_walk lin3xs6_z_h96_walk lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3r_rules lin3v16_word lin3xs6_z_v16_word.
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
From L3 Require Import lin3e83_law lin3e709_stage lin3f10_stage lin3xs6_z_f10_stage lin3v21_tight lin3v21_fser lin3v21_walk lin3xs6_z_v21_walk.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e227_relay lin3e221_blocks lin3h05_origin.
From L3 Require Import lin3k_phi lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead.
From L3 Require Import lin3xm9_trail.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Theorem trail_twoW o n Fb Q w Rr :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let g:=N.of_nat (6*Lp (PK ka)) in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 seriesW ka g (S d) (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) (S d) g [] (finalPlanO o n h)) ->
 2*S d+2*u<=cntA m o+2 -> 4<=u -> (2*p4 (upperP ka)<=Z.of_nat w<=64*p4 (upperP ka))%Z ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q,StepM d0 obj len e /\
  q+(if b then 1 else 0)=2*PK ka+7+u*(PK ka+3)+S d /\
  deadR 9 (p4 (upperP ka)) b q (lin3e105_skel.rN (N.of_nat w)) e /\
  den (rearRunsO o n h a (S d) g (trainRuns (PK ka) w Rr)) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m k j d h a u g b Ev Lc L Count Ser Sm U4 (Wlo & Whi) d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Hg:g=L6K ka) by (unfold g;apply six_gap).
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:S d<=P0K ka) by lia.
 assert (C:PK ka+7+u*(PK ka+3)+S d+2<=lin3e707_train.ceiling ka+(2+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). nia. }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka g (S d) _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(unfold PK;lia) C D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 assert (PKb:422<=PK ka) by (unfold PK;lia).
 assert (Mu:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 rewrite Hg in *.
 destruct (gap_trainR 8 ka b w1 xs (L6K ka) d1 R8 K ltac:(lia) ltac:(destruct b;lia) Bx
   (proj1 (last_gap ka K)) Lv) as (d2 & V & Af).
 set (q2:=w1+length xs+(if b then 0 else 1)) in *.
 set (c:=resM b xs (L6K ka)) in *.
 assert (Cc:c=2 \/ c=4).
 { unfold c,resM. rewrite (proj2 (last_gap ka K)). destruct b;[destruct xs|];auto. }
 assert (Q2:q2+3=PK ka+7+u*(PK ka+3)+S d) by (unfold q2;destruct b;lia).
 assert (C2:q2+PK ka+1<=lin3e707_train.ceiling ka).
 { unfold PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r in *.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). nia. }
 pose proof (small_cost (P0K ka) (q2+PK ka) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C2;lia)) as Sc.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP ka))%Z) by lia.
 destruct (dead_liftR 8 ka b q2 c (N.of_nat w) (p4 (upperP ka)) d2 R8 R9 K ltac:(lia) C2 Cc Y64
   (lift_ok 8 (upperP ka) (q2+PK ka) R8 ltac:(unfold upperP,Pnx;lia))
   ltac:(rewrite nat_N_Z;lia) Af) as (e & E & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) (wordM_law _ _ _ _ E))) as Run.
 do 2 eexists. exists e,(q2+PK ka+(if b then 2 else 3)).
 split;[exact Run|]. split;[destruct b;lia|]. split;[exact Me|].
 symmetry. cbv beta. rewrite <-(dead_render ka w Rr),<-markers,<-(Eq (trainRuns (PK ka) w Rr)). reflexivity.
Qed.
Theorem trail_twoL o n Fb Q w Rr :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 (p4 (P0K ka)<=Z.of_N (leanGap ka i (S d) (L6K ka)))%Z -> (14<tokJ ka (i+2) (S d+2))%Z ->
 seriesT ka (leanGap ka i (S d) (L6K ka)) (S d) (tailSeedO o m+1) u (trlO ka i (S d) (L6K ka) [] (finalPlanO o n h)) ->
 2*S d+2*u<=cntA m o+2 -> 4<=u -> (2*p4 (upperP ka)<=Z.of_nat w<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN (N.of_nat w)=3 ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q,StepM d0 obj len e /\
  q=2*PK ka+7+u*(PK ka+3)+S d /\
  deadR 9 (p4 (upperP ka)) false q 3 e /\
  den (rearRunsO o n h a (S d) (L6K ka) (trainRuns (PK ka) w Rr)) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m k j d h a u i Ev Lc L Count Lr T14 Ser Sm U4 (Wlo & Whi) Wr d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:S d<=P0K ka) by lia.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (Mu:u*(PK ka+3)<=P0K ka*(2*P0K ka+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K ka<=P0K ka*P0K ka) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K ka*(2*P0K ka+5)=2*(P0K ka*P0K ka)+5*P0K ka) by lia.
 assert (Mu4:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 set (gl:=leanGap ka i (S d) (L6K ka)) in *.
 destruct (series_walkT 8 ka gl (S d) _ u _ R8 K Ser false (PK ka+7) d0 ltac:(lia) ltac:(lia) D1)
   as (d1 & w1 & obj & len & Step & Ph & I & Eq).
 assert (Gl:(Z.of_N gl<=Z.of_N (L6K ka))%Z /\ lin3e105_skel.rN gl=2).
 { assert (Pg:(0<Z.of_N gl)%Z) by lia.
   unfold gl,leanGap in Pg |- *.
   pose proof (Z.mul_div_le (tokJ ka (i+2) (S d+2)-14) 3 ltac:(lia)) as Dv.
   assert (D0':(0<=(tokJ ka (i+2) (S d+2)-14)/3)%Z) by (apply Z.div_pos;lia).
   split;[lia|]. rewrite gap_res by lia. exact (proj2 (last_gap ka K)). }
 destruct Gl as (Gl1 & Gl2).
 destruct (lin3xs6_z_xm9_core.lean_dead ka (lastSide false u) w1 d1 gl (N.of_nat w) K ltac:(lia) ltac:(lia) Lr Gl1 Gl2
   ltac:(rewrite nat_N_Z;exact (conj Wlo Whi)) Wr Ph) as (d2 & e & E2 & E5 & Me).
 assert (E2':vobj d1 (lin3e51_sweepv.OA [] gl)=Some d2) by exact E2.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E2') (wordM_law _ _ _ _ E5))) as Run.
 do 2 eexists. exists e,(w1+PK ka+5).
 split;[exact Run|]. split;[lia|]. split;[exact Me|].
 symmetry. cbv beta. rewrite <-(dead_render ka w Rr).
 cbn [lin3e51_sweepv.objsV map lin3d25_train.trainR].
 rewrite <-(Eq (trainRuns (PK ka) w Rr)). reflexivity.
Qed.
