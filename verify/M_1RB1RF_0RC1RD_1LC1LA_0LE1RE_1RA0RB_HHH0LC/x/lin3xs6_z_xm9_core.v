(* lin3xs6_z_xm9_core: lin3xm9_core WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xm9_core. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3e709_stage lin3f10_stage lin3xs6_z_f10_stage lin3d25_train lin3e51_sweepv lin3v21_fser lin3v21_tight lin3v21_walk lin3xs6_z_v21_walk lin3b2_rle lin3e105_skel lin3e108_l1s lin3e123_tg lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e395_band lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep lin3e96_ind lin3f01_enter lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead lin3f14_child lin3xs6_z_f14_child lin3f15_child lin3h94_fold lin3h94_tail lin3h96_series lin3h96_walk lin3xs6_z_h96_walk lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3r_rules lin3v16_word lin3xs6_z_v16_word.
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
From L3 Require Import lin3xm9_core.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Theorem lean_dead k b w1 d1 (gl w:N) :
 3<=k -> 4*PK k+42<=w1 -> w1+PK k+11<=lin3e707_train.ceiling k ->
 (p4 (P0K k)<=Z.of_N gl)%Z -> (Z.of_N gl<=Z.of_N (L6K k))%Z -> lin3e105_skel.rN gl=2 ->
 (2*p4 (upperP k)<=Z.of_N w<=64*p4 (upperP k))%Z -> lin3e105_skel.rN w=3 ->
 phase_r 8 k b w1 d1 ->
 exists d2 d5,vend d1 true gl=Some d2 /\
  vobj d2 (view k (OFull (w,[])))=Some d5 /\
  lin3xs6_z_e714_reserve.margin 9 (p4 (upperP k)) KV 1 (w1+PK k+5) 3 d5.
Proof.
 intros K W1 Cw Lr Gl1 Gl2 Wb Wr Ph.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 pose proof (last_gap k K) as ((Gb1 & Gb2) & _).
 pose proof (small_cost (P0K k) w1 ltac:(lia) ltac:(unfold lin3e707_train.ceiling in Cw;lia)) as Sw.
 pose proof (small_cost (P0K k) (w1+PK k+2) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in Cw;lia)) as Sc.
 destruct b;cbn [phase_r] in Ph.
 - destruct (end_r 8 (p4 (PK k)) KE 1 w1 d1 gl KV 1 (3+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate)
     Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2.
   destruct (dead_liftV 8 k (3+w1) w (p4 (upperP k)) d2 R8 R9 K ltac:(lia) ltac:(lia) Y64
     (lift_ok 8 (upperP k) (3+w1+(PK k-1)) R8 ltac:(unfold upperP,Pnx;lia))
     ltac:(replace (3+w1+(PK k-1)) with (w1+PK k+2) by lia;lia) M2) as (d5 & E5 & Me).
   exists d2,d5. split;[exact E2|]. split;[exact E5|].
   rewrite Wr in Me. unfold deadR in Me. replace (w1+PK k+5) with (3+w1+PK k+2) by lia. exact Me.
 - destruct (end_r 8 (p4 (PK k)) K1 0 w1 d1 gl KE 1 (2+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate)
     Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2.
   destruct (dead_liftR 8 k false (2+w1) 2 w (p4 (upperP k)) d2 R8 R9 K ltac:(lia) ltac:(lia)
     (or_introl eq_refl) Y64
     (lift_ok 8 (upperP k) (2+w1+PK k) R8 ltac:(unfold upperP,Pnx;lia))
     ltac:(replace (2+w1+PK k) with (w1+PK k+2) by lia;lia) M2) as (d5 & E5 & Me).
   exists d2,d5. split;[exact E2|]. split;[exact E5|].
   rewrite Wr in Me. unfold deadR in Me. replace (w1+PK k+5) with (2+w1+PK k+3) by lia. exact Me.
Qed.
