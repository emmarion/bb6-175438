(* lin3xs6_z_v14_pinchw: lin3v14_pinchw WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v14_pinchw. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e136_foldv lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e456_mar lin3e51_wakef lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_trail lin3f10_guard lin3xs6_z_f10_guard lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i39_walk lin3xs6_z_i39_walk lin3r_rules lin3v04_frozen lin3xs6_z_v04_frozen lin3v04_pass lin3xs6_z_v04_pass lin3v14_pinchm lin3xs6_z_v14_pinchm.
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
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e221_full lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3f01_trail lin3f01_enter lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_trail lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e213_train lin3e216_room lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3i03_meter lin3i39_walk lin3xs6_z_i39_walk lin3e731_render lin3e136_foldv lin3e51_wakef lin3e17_law lin3v04_frozen lin3xs6_z_v04_frozen lin3e93_sweep.
From L3 Require Import lin3v14_pinchw.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem merge_pinch_word n q Fb g cr R Rr src :
 let ka:=level n in let m:=S n in let i:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let a:=trailIndex ka h in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in let p:=2*PK ka+3 in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables ka (i+2) (S d) -> ~mergeOK ka (i+2) (S d) ->
 4<=u -> (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN g=3 ->
 bchk p cr=true -> (p4 (upperP ka)<=Z.of_N (cr-bneed p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=itemV (Bword (PK ka) cr) (den Rr 0inf) ->
 tailAt n (Lres m Fb) h a (S d) g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m Fb) m
   (lin3xs6_z_v04_pass.mergedR (p4 (upperP ka)) b (lin3e456_mar.sweep_size m+3*PK ka+9+u*(PK ka+3)+S d)
     (lin3e105_skel.rN (cr-bneed p))) (den Rr) dst.
Proof.
 intros ka m i d h a u b p Ev Lc Room Count En Bad U4 Pay Cap Res Bc (Clo & Chi) HR Start.
 destruct (lin3xs6_z_v14_pinchm.met_merge_pinch n q Fb g R src Ev Lc Room Count En Bad U4 Pay Cap Start)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En1).
 fold ka m in Sz,Qc,Cf,Cc,En1. fold h in Sz,Qc,Cf,Cc,En1. fold u in Sz,Qc,Cf,Cc,En1. fold b in Cf,Cc,En1.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 set (Qe:=fun e:sst=>lin3xs6_z_v04_pass.mergedR (p4 (upperP ka)) b (qe+p+3) (lin3e105_skel.rN (cr-bneed p)) e).
 assert (St:forall s0,entryR 9 (p4 (upperP (S m+2))) b qe c s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den R 0inf=ob (den Rr 0inf)).
 { intros s0 Me. change (S m+2) with ka in Me.
   assert (Hc:if b then (c=3 \/ c=5) /\ margin 9 (p4 (upperP ka)) K1 0 qe c s0
            else c=3 /\ margin 9 (p4 (upperP ka)) KE 1 qe c s0).
   { unfold entryR in Me. rewrite Res in Cf,Cc. destruct b.
     - split;[destruct Cc as [E|E];rewrite E;[left|right];reflexivity|exact Me].
     - split;[exact (Cf eq_refl)|exact Me]. }
   assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)).
   { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. nia. }
   assert (Qc2:qe+p+1<=(4*P0K ka+16)^2).
   { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. nia. }
   pose proof (small_cost (P0K ka) qe ltac:(lia) ltac:(lia)) as V0.
   pose proof (small_cost (P0K ka) (qe+p) ltac:(lia) ltac:(lia)) as V1.
   pose proof (small_cost (P0K ka) (qe+p+1) ltac:(lia) ltac:(lia)) as V2.
   pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
   pose proof (compare_p4 (P0K ka) p ltac:(unfold p;lia)) as Cp.
   pose proof (compare_p4 p (upperP ka) ltac:(unfold p;lia)) as Cu.
   destruct (frozen_entry 9 (upperP ka) (PK ka) b qe c s0 cr
     ltac:(unfold rOK;lia) ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;exact Lim)
     ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) Hc) as (e & E & Mf).
   fold p in Mf.
   do 2 eexists. exists e. split;[exact (vitemVM_ok _ _ _ E)|]. split.
   - unfold Qe,lin3xs6_z_v04_pass.mergedR. destruct b;exact Mf.
   - exact HR. }
 destruct (met_step _ m _ Qe _ (den Rr) mid St En1) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|].
 unfold Qe in Md.
 replace (lin3e456_mar.sweep_size m+3*PK ka+9+u*(PK ka+3)+S d) with (qe+p+3) by (rewrite Sz;unfold p,d;lia).
 exact Md.
Qed.
