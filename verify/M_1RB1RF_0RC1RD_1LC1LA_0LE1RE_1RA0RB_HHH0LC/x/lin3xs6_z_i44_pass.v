(* lin3xs6_z_i44_pass: lin3i44_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i44_pass. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e137_cnt lin3e20_zone lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_rear lin3e227_relay lin3e331_unit lin3e35_kap lin3e36_res lin3e37_lean lin3e703_balance lin3e703_open lin3e704_size lin3e707_token lin3e707_train lin3e709_walk lin3e83_law lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_child lin3xs6_z_f14_child lin3f16_price lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_series lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i39_series lin3i39_walk lin3xs6_z_i39_walk lin3r_rules.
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
From L3 Require Import lin3e227_relay lin3e37_lean lin3e137_cnt lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e36_res lin3e83_law lin3e35_kap lin3e703_open lin3e703_balance lin3e704_size lin3e93_sweep.
From L3 Require Import lin3e331_unit lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e216_room lin3e93_sweep lin3f14_child lin3xs6_z_f14_child lin3e709_walk lin3e707_token lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3xs6_z_i39_walk lin3i39_series lin3f16_price lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i03_lead.
From L3 Require Import lin3i44_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Definition enteredM (M:Z) m (b:bool) (q c:nat) (Rr:list run) (dst:Q*tape) : Prop :=
 metAt M m (fun e=>entryR 9 (p4 (upperP (S m+2))) b q c e) (den Rr) dst.
Theorem pass_oneS o n Fb Q s0 m0 Rr :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 let g:=(bigToken s0 m0-2)%N in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> (4*2^pK ka<=3840*Yq ka i (2+d))%Z ->
 4<=u ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q c,StepM d0 obj len e /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ (c=3 \/ (b=true /\ c=5)) /\
  entryR 9 (p4 (upperP ka)) b q c e /\
  den (rearRunsO o n k a d g Rr) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m k j d a u i g b Ev Lc L Count Gt Cd Bad Full U4 d0 (P & D0).
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K Gt) Cd))). }
 destruct (carried_token ka _ _ s0 m0 K Gt Cd) as ((Tlo & Thi) & Tm).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s0 m0)-2)%Z).
 { unfold g. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in Tlo,Thi,Tm.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact Tm. }
 destruct (series_one o n Q g L Count Gt Bad Full Pay) as (Ser & U1 & Sm & _).
 fold ka m k j d a u i in Ser,Sm.
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:d<=P0K ka) by lia.
 assert (C:PK ka+7+u*(PK ka+3)+d+2<=lin3e707_train.ceiling ka+(2+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). nia. }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka g d _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(unfold PK;lia) C D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 assert (PKb:422<=PK ka) by (unfold PK;lia).
 assert (Mu:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Fp:(0<p4 (upperP ka))%Z) by lia.
 destruct (gap_entryR 8 ka b w1 xs g (p4 (upperP ka)) d1 R8 R9 K ltac:(lia) ltac:(destruct b;lia) Bx Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:(unfold upperP,Pnx;lia))
   ltac:(lia) Lv) as (e & V & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V)) as Run.
 do 2 eexists. exists e,(w1+length xs+(if b then 0 else 1)),(resE b xs g).
 split;[exact Run|]. split;[destruct b;lia|]. split.
 - unfold resE. rewrite Rg. destruct b;[destruct xs;[right;split;reflexivity|left;reflexivity]|left;reflexivity].
 - split;[exact Me|]. symmetry. cbv beta. rewrite <-markers,<-(Eq Rr). reflexivity.
Qed.
Theorem met_pass_one M o n Fb Q s0 m0 Rr src :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 let g:=(bigToken s0 m0-2)%N in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> (4*2^pK ka<=3840*Yq ka i (2+d))%Z ->
 4<=u ->
 frontM M m Fb (rearRunsO o n k a d g Rr) src ->
 exists dst q c,src -[tm]->* dst /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ (c=3 \/ (b=true /\ c=5)) /\
  enteredM M m b q c Rr dst.
Proof.
 intros ka m k j d a u i g b Ev Lc L Count Gt Cd Bad Full U4 Fr.
 set (Qe:=fun e:sst=>exists q c,q+3=PK ka+7+u*(PK ka+3)+d /\ (c=3 \/ (b=true /\ c=5)) /\
     entryR 9 (p4 (upperP ka)) b q c e).
 assert (St:forall s,frontP m Fb s -> exists ob len e,StepM s ob len e /\ Qe e /\
   den (rearRunsO o n k a d g Rr) 0inf=ob (den Rr 0inf)).
 { intros s F0.
   destruct (pass_oneS o n Fb Q s0 m0 Rr Ev Lc L Count Gt Cd Bad Full U4 s F0) as (obj & len & e & q & c & St & Eq & Cc & De & Dn).
   exists obj,len,e. split;[exact St|]. split;[exists q,c;exact (conj Eq (conj Cc De))|exact Dn]. }
 destruct (met_step M m (frontP m Fb) Qe _ (den Rr) src St Fr)
   as (dst & Run & (e & W & G & t & (q & c & Eq & Cc & De) & Rp & Ec & Mt)).
 exists dst,q,c. split;[exact Run|]. split;[exact Eq|]. split;[exact Cc|].
 exists e,W,G,t. exact (conj De (conj Rp (conj Ec Mt))).
Qed.
