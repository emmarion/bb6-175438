(* lin3xs6_z_f80_f31_pair: lin3f80_f31_pair WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f31_pair. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e525_tick lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3f10_guard lin3xs6_z_f10_guard lin3f23_bottom lin3f27_link lin3xs6_z_f27_link lin3f31_pair lin3xs6_z_f31_pair lin3f79_base.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e525_tick lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e718_object.
From L3 Require Import lin3e718_object.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e718_object lin3f23_bottom.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3f31_pair lin3xs6_z_f31_pair.
From L3 Require Import lin3f80_f31_pair.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Theorem bottom_pair1 mg P y g q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> feeOK1 P y -> wordOK P g ->
 Z.to_nat (mg-536870912)+(P+40)<=q -> q+3*P+12<=limit P ->
 frontAt mg P F1 q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) F1 (q+3*P+9) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L Fee (Chk & Wl & Wu & Wr) Q Lim H.
 assert (R1:rOK (mg+1)) by (unfold rOK in *;lia).
 destruct (bottom_unit1 mg P F1 y q s R0 L ltac:(discriminate) Fee Q ltac:(lia) H) as (e & O & M).
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L1.
 destruct (word_one (mg+1) P (q+P+4) e g R1 ltac:(replace (mg+1+1)%Z with (mg+2)%Z by lia;exact R2) L
   ltac:(unfold Pnx in *;lia) ltac:(lia) ltac:(lia) Chk
   (conj (Wl (q+P+4+(2*P+3)) ltac:(lia)) Wu) M) as (a & It & End).
 rewrite Wr in End. replace (mg+1+1)%Z with (mg+2)%Z in End by lia.
 do 2 eexists. exists a.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split.
 - unfold frontAt. cbn [fK fH]. replace (q+3*P+9) with (q+P+4+(2*P+3)+2) by lia. exact End.
 - intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),frozen_rear. reflexivity.
Qed.
