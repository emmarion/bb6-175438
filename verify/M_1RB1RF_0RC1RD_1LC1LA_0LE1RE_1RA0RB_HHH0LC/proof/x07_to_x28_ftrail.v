(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper
 e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e331_pack_to_pack e33_to_e115_p10 e395_to_e761_measure e448_to_f23_slots e477_to_f03_head
 e708_to_x04_series e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e84_to_e714_step e84_to_zq_form
 f11_to_f80_f12_child f14_to_v07_marg h94_to_x28_fser.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x07_ffold.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3e331_unit
 lin3e707_train lin3f10_guard lin3f11_walk lin3e216_room lin3f14_child lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series
 lin3h94_fold lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3e93_sweep lin3h94_tail.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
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
  lin3i44_pass.enteredM (lin3e395_band.initial_width m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev One Ser Sm Xa N0 U4 Pay Cap At.
 destruct (met_final_foldO o n Fb h a t g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO o n Fb h a t g R c2 Ev One F) as (mid & R3 & Fr).
 set (Qe:=fun e:sst=>exists qe c,qe+3=PK k+7+u*(PK k+3)+t /\
   (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
   (b=false -> c=lin3e105_skel.rN g) /\ (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
   lin3i39_walk.entryR 9 (p4 (upperP (S m+2))) b qe c e).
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
   assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;(clear - Big k;lia)).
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
   destruct (gap_entryR 8 k b w1 xs g (p4 (upperP k)) d1 R8 R9 K ltac:(clear - Big PKe U4 UPe W0 k m u;lia) ltac:(destruct b;(clear - Big Cl Cs I Mu PKe Sm U4 UPe k m u;lia)) Bx Up
     (lift_ok 8 (upperP k) w1 R8 ltac:(clear - Big Mu4 PKe U4 UPe W0 k m u;lia))
     ltac:(clear - Cap Glo Pay k;lia) Lv) as (e1 & V4 & Me).
   pose proof (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V4)) as Run.
   do 2 eexists. exists e1. split;[exact Run|]. split.
   - exists (w1+length xs+(if b then 0 else 1)),(resE b xs g).
     split;[destruct b;(clear - I k u;lia)|]. split;[destruct b;(clear - Big Cl Cs I Mu PKe Sm U4 UPe W0 k m u;lia)|].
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
End lin3x07_ffold.

Module lin3x28_ftrail.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3e707_train
 lin3f10_guard lin3f11_walk lin3e213_train lin3e216_room lin3e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3i39_walk
 lin3e17_law lin3e93_sweep lin3i03_meter lin3h94_tail lin3h94_fold lin3e731_render lin3e136_foldv lin3e51_wakef lin3v04_frozen.
Local Notation rN := lin3e105_skel.rN.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem full_exitO o n Fb h a t g cr R (Rr:list run) src :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in let b:=Nat.even u in let p:=2*PK k+3 in
 Nat.even m=true -> leftCountO o m=1 -> 3<=k ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 seriesW k g t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (finalPlanO o n h)) ->
 2*t+2*u<=cntA m o+2 -> 4<=u ->
 (L6K k<=g)%N -> rN g=3 -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z -> rN (cr-bneed p)=3 ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 tailAtO o n (Lres m Fb) h a t g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m Fb) m
   (lin3v04_pass.mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+t) 3) (den Rr) dst.
Proof.
 intros k m u b p Ev One K Xa N0 Ser Sm U4 Pay Rg Cg Bc (Clo & Chi) Rs H At.
 destruct (lin3x07_ffold.fold_enteredO o n Fb h a t g R src Ev One Ser Sm Xa N0 U4 Pay Cg At)
   as (mid & qe & c & Run & Qe & (Q0 & Qm) & Cf & Cc & En).
 fold k m u in Qe,Qm. fold k m u b in En,Cf. rewrite Rg in Cf,Cc. change (4+3 mod 2) with 5 in Cc.
 unfold lin3i44_pass.enteredM in En. change (S m+2) with k in En.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;(clear - Big k; lia)).
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Lim:qe+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. (clear - Big Cl Qm Sq k; nia). }
 assert (Qc:qe+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. (clear - Big Cl Lim Mu4 PKe Qe Qm Sm Sq U4 UPe k m p u; nia). }
 pose proof (small_cost (P0K k) qe ltac:((clear - Big k; lia)) ltac:(lia)) as V0.
 pose proof (small_cost (P0K k) (qe+p) ltac:((clear - Big k; lia)) ltac:(clear - Qc k p;lia)) as V1.
 pose proof (small_cost (P0K k) (qe+p+1) ltac:(lia) ltac:((clear - Qc k p; lia))) as V2.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe k; lia))) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;(clear - Big PKe UPe k;lia))) as Cu.
 set (Qf:=fun e:sst=>lin3v04_pass.mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+t) 3 e).
 match type of En with metAt _ _ ?S _ _ => set (Sf:=S) in En end.
 assert (St:forall s0,Sf s0 -> exists ob len e,StepM s0 ob len e /\ Qf e /\ den R 0inf=ob (den Rr 0inf)).
 { intros s0 F0. unfold Sf in F0.
   assert (Hc:if b then (c=3 \/ c=5) /\ margin 9 (p4 (upperP k)) K1 0 qe c s0
              else c=3 /\ margin 9 (p4 (upperP k)) KE 1 qe c s0).
   { unfold lin3i39_walk.entryR in F0. destruct b;[split;[exact Cc|exact F0]|split;[exact (Cf eq_refl)|exact F0]]. }
   destruct (frozen_entry 9 (upperP k) (PK k) b qe c s0 cr
     ltac:(unfold rOK;(clear; lia)) ltac:((clear - Big PKe UPe k; lia)) ltac:(fold p;unfold p;(clear - Big PKe UPe k;lia)) ltac:((clear - Big PKe Qe U4 k m u; lia)) ltac:(fold p;exact Lim)
     ltac:(fold p;(clear - B1 Cp Lz V0 k p; lia)) ltac:(fold p;(clear - B1 Cp Cu Lz k p; lia)) Bc ltac:(fold p;(clear - B1 Clo Cp Cu V1 k p;lia)) ltac:(fold p;(clear - B1 Chi Clo Cp Cu V2 k p;lia)) Hc) as (e & E & Mf).
   fold p in Mf. rewrite Rs in Mf.
   do 2 eexists. exists e. split;[exact (vitemVM_ok _ _ _ E)|]. split;[|exact H].
   unfold Qf,lin3v04_pass.mergedR.
   replace (3*PK k+10+u*(PK k+3)+t) with (qe+p+3) by (unfold p;lia).
   destruct b;exact Mf. }
 destruct (met_step _ m Sf Qf _ (den Rr) mid St En) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|exact Md].
Qed.
End lin3x28_ftrail.
