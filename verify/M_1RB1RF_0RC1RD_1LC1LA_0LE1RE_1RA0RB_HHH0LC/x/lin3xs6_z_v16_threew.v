(* lin3xs6_z_v16_threew: lin3v16_threew WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v16_threew. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e136_foldv lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e37_lean lin3e456_mar lin3e51_wakef lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e787_stop lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_guard lin3f01_trail lin3f10_guard lin3xs6_z_f10_guard lin3f14_child lin3xs6_z_f14_child lin3h94_fold lin3h96_series lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i08_pass lin3xs6_z_i08_pass lin3i39_walk lin3xs6_z_i39_walk lin3r_rules lin3v04_frozen lin3xs6_z_v04_frozen lin3v04_pass lin3xs6_z_v04_pass lin3v16_three lin3xs6_z_v16_three.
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
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3e787_stop lin3f01_trail lin3f01_enter lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e331_unit lin3f01_trail lin3f01_guard lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e213_train lin3e216_room lin3f14_child lin3xs6_z_f14_child lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i03_lead lin3i39_walk lin3xs6_z_i39_walk lin3e731_render lin3e136_foldv lin3e51_wakef lin3e17_law lin3v04_frozen lin3xs6_z_v04_frozen lin3e93_sweep.
From L3 Require Import lin3v16_threew.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem three_pinch_word n q Fb g cr R Rr src :
 let ka:=level n in let m:=S n in let i:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let a:=trailIndex ka h in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in let p:=2*PK ka+3 in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop ka q=lin3e787_stop.CrossThree ->
 lin3f01_guard.tailArith ka q lin3e787_stop.CrossThree ->
 4<=u -> (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN g=3 ->
 bchk p cr=true -> (p4 (upperP ka)<=Z.of_N (cr-bneed p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=itemV (Bword (PK ka) cr) (den Rr 0inf) ->
 tailAt n (Lres m Fb) h a (S d) g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m Fb) m
   (lin3xs6_z_v04_pass.mergedR (p4 (upperP ka)) b (lin3e456_mar.sweep_size m+3*PK ka+9+u*(PK ka+3)+S d)
     (lin3e105_skel.rN (cr-bneed p))) (den Rr) dst.
Proof.
 intros ka m i d h a u b p Ev Lc Room Count Stop Ar U4 Pay Cap Res Bc (Clo & Chi) HR Start.
 destruct (lin3xs6_z_v16_three.met_three_pinch n q Fb g R src Ev Lc Room Count Stop Ar U4 Pay Cap Start)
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
Theorem three_trailS n q Fb g cr R Rr :
 let ka:=level n in let m:=S n in let i:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let a:=trailIndex ka h in let u:=turnsLeft m h in
 let b:=Nat.even u in let p:=2*PK ka+3 in
 Nat.even m=true -> leftCount m=1 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop ka q=lin3e787_stop.CrossThree ->
 lin3f01_guard.tailArith ka q lin3e787_stop.CrossThree ->
 4<=u -> (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN g=3 ->
 bchk p cr=true -> (p4 (upperP ka)<=Z.of_N (cr-bneed p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=itemV (Bword (PK ka) cr) (den Rr 0inf) ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  lin3xs6_z_v04_pass.mergedR (p4 (upperP ka)) b (3*PK ka+10+u*(PK ka+3)+S d) (lin3e105_skel.rN (cr-bneed p)) e /\
  den (rearRunsO false n h a (S d) g R) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m i d h a u b p Ev Lc Room Count Stop Ar U4 Pay Cap Res Bc (Clo & Chi) HR d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (lin3v16_three.three_series n q g Room Count Stop Ar Pay) as (Ser & U1 & Sm & _).
 fold ka m i d h a u in Ser,Sm.
 pose proof (count_smallO false n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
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
 destruct (series_walkR 8 ka g (S d) _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(lia) ltac:(lia) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 pose proof (proj1 (proj1 (last_gap ka K))) as Glo.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 destruct (gap_entryR 8 ka b w1 xs g (p4 (upperP ka)) d1 R8 R9 K ltac:(lia) ltac:(destruct b;lia) Bx Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:(lia))
   ltac:(lia) Lv) as (e1 & V4 & Me).
 set (qe:=w1+length xs+(if b then 0 else 1)) in *.
 assert (Qe:qe+3=PK ka+7+u*(PK ka+3)+S d) by (unfold qe;destruct b;lia).
 set (c:=resE b xs g) in *.
 assert (Hc:if b then (c=3 \/ c=5) /\ margin 9 (p4 (upperP ka)) K1 0 qe c e1
            else c=3 /\ margin 9 (p4 (upperP ka)) KE 1 qe c e1).
 { unfold c,resE,entryR in *. rewrite Res in *. destruct b;[split;[destruct xs;auto|exact Me]|split;[reflexivity|exact Me]]. }
 assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. nia. }
 assert (Qc:qe+p+1<=(4*P0K ka+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. nia. }
 pose proof (small_cost (P0K ka) qe ltac:(lia) ltac:(lia)) as V0.
 pose proof (small_cost (P0K ka) (qe+p) ltac:(lia) ltac:(lia)) as V1.
 pose proof (small_cost (P0K ka) (qe+p+1) ltac:(lia) ltac:(lia)) as V2.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K ka) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP ka) ltac:(unfold p;lia)) as Cu.
 destruct (frozen_entry 9 (upperP ka) (PK ka) b qe c e1 cr
   ltac:(unfold rOK;lia) ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;exact Lim)
   ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) Hc) as (e & E & Mf).
 fold p in Mf.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (vitemVM_ok _ _ _ E))) as Run.
 do 2 eexists. exists e.
 split;[exact Run|]. split.
 - unfold lin3xs6_z_v04_pass.mergedR. replace (3*PK ka+10+u*(PK ka+3)+S d) with (qe+p+3) by (unfold p;lia).
   destruct b;exact Mf.
 - symmetry. cbv beta. rewrite <-HR,<-markers,<-(Eq R). reflexivity.
Qed.
