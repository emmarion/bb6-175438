(* lin3xs6_z_v07_odd: lin3v07_odd WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v07_odd. *)
From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e37_lean lin3e51_wakef lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep lin3f01_enter lin3f10_guard lin3xs6_z_f10_guard lin3f14_child lin3xs6_z_f14_child lin3h94_fold lin3h96_series lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i39_walk lin3xs6_z_i39_walk lin3v07_series lin3v07_zero lin3xs6_z_v07_zero.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e221_full lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3f01_enter lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e331_unit lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e213_train lin3e216_room lin3f14_child lin3xs6_z_f14_child lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i03_lead lin3i39_walk lin3xs6_z_i39_walk lin3e51_wakef lin3e17_law lin3e93_sweep lin3v07_zero lin3xs6_z_v07_zero lin3v07_series.
From L3 Require Import lin3v07_odd.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem short_trailO n q Fb g cr R Rr :
 let ka:=level n in let m:=S n in let i:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let a:=trailIndex ka h in let u:=turnsLeft m h in
 let p:=2*PK ka+2 in
 Nat.even m=true -> leftCount m=1 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables ka (i+2) (S d) -> ~mergeOK ka (i+2) (S d) ->
 4<=u -> Nat.even u=false ->
 (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN g=0 ->
 (bnE p<=cr)%N -> (p4 (upperP ka)<=Z.of_N (cr-bnE p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=fzB p ([S0]^^(N.to_nat cr) *> den Rr 0inf) ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  margin 9 (p4 (upperP ka)) K1 0 (3*PK ka+11+u*(PK ka+3)+d) (lin3e105_skel.rN (cr-bnE p)) e /\
  den (rearRunsO false n h a (S (S d)) g R) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m i d h a u p Ev Lc Room Count En Bad U4 Ue Pay Cap Res Bc (Clo & Chi) HR d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (short_series n q g Room Count En Bad Pay) as (Ser & U1 & Sm & _).
 fold ka m i d h a u in Ser,Sm.
 pose proof (count_smallO false n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:S (S d)<=P0K ka) by lia.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (Mu:u*(PK ka+3)<=P0K ka*(2*P0K ka+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K ka<=P0K ka*P0K ka) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K ka*(2*P0K ka+5)=2*(P0K ka*P0K ka)+5*P0K ka) by lia.
 assert (Mu4:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka g (S (S d)) _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(lia) ltac:(lia) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with (Nat.even u) in Lv,I. rewrite Ue in Lv,I.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 pose proof (proj1 (proj1 (last_gap ka K))) as Glo.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 destruct (gap_entryR 8 ka false w1 xs g (p4 (upperP ka)) d1 R8 R9 K ltac:(lia) ltac:(lia) Bx Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:(lia))
   ltac:(lia) Lv) as (e1 & V4 & Me).
 set (qe:=w1+length xs+1) in *.
 assert (Qe:qe+3=PK ka+7+u*(PK ka+3)+S (S d)) by (unfold qe;lia).
 assert (Mc:margin 9 (p4 (upperP ka)) KE 1 qe 0 e1).
 { unfold entryR,resE in Me. rewrite Res in Me. exact Me. }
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
 destruct (zero_word 9 (upperP ka) p qe e1 cr
   ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
   ltac:(lia) ltac:(lia) Bc ltac:(lia) Mc) as (e & E & Mf).
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (zero_motion _ _ _ _ E))) as Run.
 do 2 eexists. exists e.
 split;[exact Run|]. split.
 - replace (3*PK ka+11+u*(PK ka+3)+d) with (qe+p+3) by (unfold p;lia). exact Mf.
 - symmetry. cbv beta. rewrite <-HR,<-markers,<-(Eq R). reflexivity.
Qed.
