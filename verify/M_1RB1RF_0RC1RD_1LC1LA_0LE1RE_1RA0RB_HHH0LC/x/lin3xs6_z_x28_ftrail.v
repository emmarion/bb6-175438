(* lin3xs6_z_x28_ftrail: lin3x28_ftrail WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x28_ftrail. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e108_l1s lin3e136_foldv lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e395_band lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e93_sweep lin3e96_ind lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3h94_fold lin3h94_tail lin3i03_meter lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3r_rules lin3v04_frozen lin3xs6_z_v04_frozen lin3v04_pass lin3xs6_z_v04_pass lin3x07_ffold lin3xs6_z_x07_ffold.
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
From L3 Require Import lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3e213_train lin3e216_room lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3i39_walk lin3xs6_z_i39_walk lin3e731_render lin3e136_foldv lin3e51_wakef lin3e17_law lin3v04_frozen lin3xs6_z_v04_frozen lin3e93_sweep lin3i03_meter lin3h94_tail lin3h94_fold.
From L3 Require Import lin3e731_render lin3e136_foldv lin3e51_wakef lin3v04_frozen lin3xs6_z_v04_frozen.
From L3 Require Import lin3x28_ftrail.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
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
   (lin3xs6_z_v04_pass.mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+t) 3) (den Rr) dst.
Proof.
 intros k m u b p Ev One K Xa N0 Ser Sm U4 Pay Rg Cg Bc (Clo & Chi) Rs H At.
 destruct (lin3xs6_z_x07_ffold.fold_enteredO o n Fb h a t g R src Ev One Ser Sm Xa N0 U4 Pay Cg At)
   as (mid & qe & c & Run & Qe & (Q0 & Qm) & Cf & Cc & En).
 fold k m u in Qe,Qm. fold k m u b in En,Cf. rewrite Rg in Cf,Cc. change (4+3 mod 2) with 5 in Cc.
 unfold lin3xs6_z_i44_pass.enteredM in En. change (S m+2) with k in En.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Lim:qe+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. nia. }
 assert (Qc:qe+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. nia. }
 pose proof (small_cost (P0K k) qe ltac:(lia) ltac:(lia)) as V0.
 pose proof (small_cost (P0K k) (qe+p) ltac:(lia) ltac:(lia)) as V1.
 pose proof (small_cost (P0K k) (qe+p+1) ltac:(lia) ltac:(lia)) as V2.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 set (Qf:=fun e:sst=>lin3xs6_z_v04_pass.mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+t) 3 e).
 match type of En with metAt _ _ ?S _ _ => set (Sf:=S) in En end.
 assert (St:forall s0,Sf s0 -> exists ob len e,StepM s0 ob len e /\ Qf e /\ den R 0inf=ob (den Rr 0inf)).
 { intros s0 F0. unfold Sf in F0.
   assert (Hc:if b then (c=3 \/ c=5) /\ margin 9 (p4 (upperP k)) K1 0 qe c s0
              else c=3 /\ margin 9 (p4 (upperP k)) KE 1 qe c s0).
   { unfold lin3xs6_z_i39_walk.entryR in F0. destruct b;[split;[exact Cc|exact F0]|split;[exact (Cf eq_refl)|exact F0]]. }
   destruct (frozen_entry 9 (upperP k) (PK k) b qe c s0 cr
     ltac:(unfold rOK;lia) ltac:(lia) ltac:(fold p;unfold p;lia) ltac:(lia) ltac:(fold p;exact Lim)
     ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) Hc) as (e & E & Mf).
   fold p in Mf. rewrite Rs in Mf.
   do 2 eexists. exists e. split;[exact (vitemVM_ok _ _ _ E)|]. split;[|exact H].
   unfold Qf,lin3xs6_z_v04_pass.mergedR.
   replace (3*PK k+10+u*(PK k+3)+t) with (qe+p+3) by (unfold p;lia).
   destruct b;exact Mf. }
 destruct (met_step _ m Sf Qf _ (den Rr) mid St En) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|exact Md].
Qed.
