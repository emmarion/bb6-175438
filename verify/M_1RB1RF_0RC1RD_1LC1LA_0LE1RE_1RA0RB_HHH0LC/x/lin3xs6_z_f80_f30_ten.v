(* lin3xs6_z_f80_f30_ten: lin3f80_f30_ten WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f30_ten. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e17_val lin3e20_zone lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e739_pay lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f17_item lin3xs6_z_f17_item lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3f30_ten lin3f79_base.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e105_skel lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e93_sweep.
From L3 Require Import lin3e718_object lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e718_object lin3f17_item lin3xs6_z_f17_item lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e739_pay lin3e525_tick lin3e718_object lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e714_step lin3xs6_z_e714_step lin3f17_item lin3xs6_z_f17_item.
From L3 Require Import lin3f30_ten.
From L3 Require Import lin3f80_f30_ten.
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
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Theorem loose_link mg C k h q s g :
 rOK mg -> 128<=C -> k<>KV -> looseBand C g -> Z.to_nat (mg-536870912)+(C+38)<=q -> q+C+1<=limit C ->
 margin mg (p4 C) k h q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (mg+1) (p4 (PEof C)) (looseK k) (looseH k h) (looseQ k h (q+C+1)) (rN g) e /\
  forall T,den (trailRuns [sixGap C] (runsA C (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L J [G B] Q U H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (lin3xs6_z_f17_item.paid_train mg k h R1 J C q s L ltac:(lia) U H) as (a & Tr & Va).
 unfold lin3xs6_z_f17_item.creditG in Va.
 pose proof (lin3e707_cost.small_cost C (q+C+1) L U) as S0.
 pose proof (big_price C L) as Y.
 pose proof (lift_any mg (p4 C) (PEof C) k h (q+C+1) 2 a R0 (p4_nonneg C) ltac:(unfold PEof;lia) Va) as E.
 destruct (lin3xs6_z_e714_step.bank_end (mg+1) (p4 (PEof C)) k h (q+C+1) a g _ _ _
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) J E ltac:(lia) ltac:(lia) (loose_end k h (q+C+1) (rN g) J))
   as (d & O & F).
 do 2 eexists. exists d.
 split;[apply (lin3f79_base.full_motionL s (sixGap C::dtsN C) g d);cbn [vobj];rewrite Tr;exact O|].
 split;[exact F|].
 intro T. rewrite (view_unit [sixGap C] C g T ltac:(lia)). reflexivity.
Qed.
