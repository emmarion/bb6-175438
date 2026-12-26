(* lin3xs6_z_f27_link: lin3f27_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f27_link. *)
From L3 Require lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e17_val lin3e20_zone lin3e227_upper lin3e257_budget lin3e41_tow lin3e51_sweepv lin3e51_wakef lin3e525_tick lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e717_paid lin3e729_slots lin3e766_roll lin3e93_sweep lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f17_item lin3xs6_z_f17_item lin3f17_row lin3xs6_z_f17_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e227_upper lin3e525_tick lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3e717_paid lin3e715_saved lin3f17_item lin3xs6_z_f17_item lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e51_wakef lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e729_slots lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e105_skel lin3e766_roll lin3e729_slots lin3f17_item lin3xs6_z_f17_item lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition frontAt mg P fr q s := margin mg (p4 P) (fK fr) (fH fr) q 3 s.
Lemma gaps_front mg P fr gs q s :
 (1<=mg)%Z -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 frontAt mg P fr q s ->
 exists e,vtrain s gs=Some e /\
  frontAt mg P (afterGaps fr (length gs)) (q+length gs-gapAdj fr (length gs)) e.
Proof.
 intros R L T Q Lim H. unfold frontAt in *.
 destruct fr;cbn [fK fH afterGaps gapAdj] in *.
 - destruct (tagged_train mg P KE 0 gs R L ltac:(discriminate) T q s Q Lim H) as (e & E & M).
   exists e. rewrite Nat.sub_0_r. exact (conj E M).
 - destruct (tagged_train mg P K1 1 gs R L ltac:(discriminate) T q s Q Lim H) as (e & E & M).
   exists e. rewrite Nat.sub_0_r. exact (conj E M).
 - destruct T as [|g gs G0 T];cbn [length] in *.
   + exists s. replace (q+0-0) with q by lia. split;[reflexivity|exact H].
   + destruct (rejoin_h mg P 0 q s g R L ltac:(lia) H G0) as (v & X0 & V0).
     destruct (tagged_train mg P KE 0 gs R L ltac:(discriminate) T q v Q ltac:(lia) V0) as (e & X & W).
     exists e. cbn [vtrain]. rewrite X0. split;[exact X|].
     replace (q+S (length gs)-1) with (q+length gs) by lia. exact W.
Qed.
Lemma bottom_unit mg P fr y q s :
 (1<=mg)%Z -> 128<=P -> fr<>FV -> feeOK P y -> 64<=q -> q+P+4<=limit P ->
 frontAt mg P fr q s ->
 exists e,vobj s (OA (sixGap P::dtsN P) y)=Some e /\
  frontAt mg P (match fr with FE=>FV | _=>FE end) (q+P+4) e.
Proof.
 intros R L J Fee Q Lim H. unfold frontAt in *.
 assert (Jk:fK fr<>KV) by (destruct fr;try discriminate;congruence).
 destruct (lin3xs6_z_f17_item.paid_train mg (fK fr) (fH fr) R Jk P q s L Q ltac:(lia) H) as (a & Tr & Va).
 unfold lin3xs6_z_f17_item.creditG in Va.
 destruct (Fee (q+P+1) ltac:(lia)) as ([A B] & Rs).
 replace (q+P+4) with (3+(q+P+1)) by lia.
 destruct fr;cbn [fK fH] in *;[| |congruence].
 - destruct (lin3xs6_z_e714_step.bank_end mg (p4 P) KE 0 (q+P+1) a y KV 0 (3+(q+P+1)) R
     (lin3e707_cost.small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia))
     (big_price _ L) ltac:(lia) ltac:(discriminate) Va A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
 - destruct (lin3xs6_z_e714_step.bank_end mg (p4 P) K1 1 (q+P+1) a y KE 0 (3+(q+P+1)) R
     (lin3e707_cost.small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia))
     (big_price _ L) ltac:(lia) ltac:(discriminate) Va A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
Qed.
Lemma lift_cost r a n : rOK r -> a+35+Z.to_nat (r-536870912)<=n -> lin3xs6_rel.liftR r (p4 a) n.
Proof. intros (R & _) H. apply lin3xs6_rel.liftR_ok;[exact R|lia]. Qed.
