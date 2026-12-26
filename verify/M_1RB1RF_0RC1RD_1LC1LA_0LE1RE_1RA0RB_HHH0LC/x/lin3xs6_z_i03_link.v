(* lin3xs6_z_i03_link: lin3i03_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i03_link. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e723_train lin3e727_six lin3xs6_z_e727_six lin3e734_frozen lin3xs6_z_e734_frozen lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e723_train lin3e734_frozen lin3xs6_z_e734_frozen lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3h97_link lin3xs6_z_h97_link lin3i03_meter.
From L3 Require Import lin3i03_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Lemma bottom_pairS mg P y g q s :
 rOK mg -> 128<=P -> pairOK P y g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontS mg P FE q s ->
 exists obj len e,StepM s obj len e /\
  frontS (mg+1) (Pnx P) F1 (q+P+4+PEof P) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 destruct (whole_train mg false P q s R1 L Q64 ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 destruct (bank_end (mg+1) (p4 (Pnx P)) KE 1 (q+P+1) a y KV 1 (3+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (b & O & F).
 rewrite Yr in F. replace (3+(q+P+1)) with (q+P+4) in F by lia.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:wideEnough P (q+P+4)) by (unfold wideEnough;lia).
 destruct (variable_B (mg+1) P (q+P+4) b g ltac:(lia) Ch WE Pb F) as (e & X & K).
 rewrite Rb in K.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O') (vobjXM_ok _ _ _ X))|].
 split;[exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),frozen_view. reflexivity.
Qed.
