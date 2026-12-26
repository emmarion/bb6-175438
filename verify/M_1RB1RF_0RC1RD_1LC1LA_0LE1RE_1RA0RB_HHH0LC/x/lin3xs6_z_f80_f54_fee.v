(* lin3xs6_z_f80_f54_fee: lin3f80_f54_fee WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f54_fee. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e729_slots lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f17_item lin3xs6_z_f17_item lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f79_base lin3f80_f31_ten lin3xs6_z_f80_f31_ten.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e93_sweep.
From L3 Require Import lin3e718_object lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e729_slots lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e729_slots lin3e718_object lin3f17_item lin3xs6_z_f17_item lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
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
From L3 Require Import lin3e729_slots lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3e714_step lin3xs6_z_e714_step lin3e707_cost.
From L3 Require Import lin3f54_fee.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f80_f54_fee.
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
Local Opaque p4 lin3e111_marg.BQ.
Lemma bottom_fee2 mg P fr y q s :
 rOK mg -> 128<=P -> fr<>FV -> feeOK2 P y -> Z.to_nat (mg-536870912)+(Pnx P+34)<=q+P -> q+P+4<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+1) (Pnx P) (match fr with FE=>FV | _=>FE end) (q+P+4) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L J (Fl & Fu & Fr) Q Lim H. unfold frontAt in *.
 assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Jk:fK fr<>KV) by (destruct fr;try discriminate;congruence).
 destruct (lin3xs6_z_f17_item.paid_train mg (fK fr) (fH fr) R Jk P q s L ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (a & Tr & Va).
 unfold lin3xs6_z_f17_item.creditG in Va.
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as V1.
 pose proof (lin3e707_cost.small_cost (Pnx P) (q+P+1) ltac:(unfold Pnx;lia)
   ltac:(pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia));change ((4*Pnx P+16)^2) with (limit (Pnx P));lia)) as S0.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Bp.
 pose proof (Fl (q+P+1) ltac:(lia)) as A.
 replace (q+P+4) with (3+(q+P+1)) by lia.
 assert (O:exists e,vobj s (OA (sixGap P::dtsN P) y)=Some e /\
   margin (mg+1) (p4 (Pnx P)) (fK (match fr with FE=>FV | _=>FE end)) (fH (match fr with FE=>FV | _=>FE end)) (3+(q+P+1)) 3 e).
 { destruct fr;cbn [fK fH] in *;[| |congruence].
   - destruct (lin3xs6_z_e714_step.bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P+1) a y KV 0 (3+(q+P+1)) ltac:(lia)
       S0 Bp ltac:(unfold Pnx in Q;lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
     rewrite Fr in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
   - destruct (lin3xs6_z_e714_step.bank_end (mg+1) (p4 (Pnx P)) K1 1 (q+P+1) a y KE 0 (3+(q+P+1)) ltac:(lia)
       S0 Bp ltac:(unfold Pnx in Q;lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
     rewrite Fr in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V). }
 destruct O as (e & O & M).
 do 2 eexists. exists e. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split;[exact M|].
 intro T. rewrite (view_unit [sixGap P] P y T ltac:(lia)). reflexivity.
Qed.
Theorem bottom_link2 mg P fr v q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> botGuard2 P fr v -> botRoom P v (q-Z.to_nat (mg-536870912)) -> q+3*P+12<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront fr v) q' e /\ q+botLow P v<=q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L G Q Lim H. destruct v as [[[n G0] a] b].
 destruct a as [y|],b as [g|];
  try exact (lin3xs6_z_f80_f31_ten.bottom_link1 mg P fr _ q s R0 R2 L G Q Lim H).
 destruct G as (J & -> & Fee). cbn [botRoom] in Q.
 destruct (bottom_fee2 mg P fr y q s R0 L J Fee ltac:(lia) ltac:(lia) H) as (o & l & e & Run & M & D).
 exists o,l,e. exists (q+P+4). split;[exact Run|]. split;[exact M|]. split;[cbn [botLow];lia|exact D].
Qed.
Local Open Scope nat_scope.
