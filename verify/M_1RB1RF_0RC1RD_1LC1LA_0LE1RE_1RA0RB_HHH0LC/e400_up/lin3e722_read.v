From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e714_unit lin3e718_object lin3e718_six lin3e722_place lin3e722_room lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e714_unit lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e718_six lin3e718_object lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay lin3e668_law.finalCall.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
From L3 Require Import lin3e96_ind lin3e722_room lin3e722_place lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e720_law.placed lin3e720_law.merged lin3e719_room.afterRootSize.
Definition ahead P q := margin 10 (p4 (Pnx P)) KV 1 q 1.
Lemma pass_fee P q s g :
 slotSpace P q -> priceA P g -> lin3e718_six.credit P q 3 s ->
 exists d,vobj s (OA (sixGap P::dtsN P) g)=Some d /\ ahead P (q+P+4) d.
Proof.
 intros (L & Q & W & U) ([G B] & M) H.
 destruct (paid_train P q s L Q U H) as (a & T & D).
 pose proof (small_cost P _ L U) as S0.
 pose proof (big_price P L) as Y.
 assert (A:(4^12*p4 (Pnx P)<=p4 (q+P+1))%Z).
 { rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 change (4^12)%Z with 16777216%Z in A.
 pose proof (lift_reserve 9 (p4 P) (p4 (Pnx P)) KE 1 (q+P+1) 2 a ltac:(lia)
   ltac:(lia) ltac:(lia) ltac:(lia) D) as E.
 destruct (bank_end 10 (p4 (Pnx P)) KE 1 (q+P+1) a g KV 1 (3+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (d & O & F).
 rewrite M in F. exists d. unfold ahead. replace (q+P+4) with (3+(q+P+1)) by lia.
 split;[cbn [vobj];rewrite T;exact O|exact F].
Qed.
Definition atFrozen n P q R dst :=
 exists d W G t,ahead P q d /\ Rep d W G /\ dst=counted n d W G t (den R).
Theorem read_fee n P q g R c :
 slotSpace P q -> priceA P g ->
 reading n P q (trailRuns [sixGap P] (runsA P (Some g) R)) c ->
 exists dst,c -[tm]->* dst /\ atFrozen n P (q+P+4) R dst.
Proof.
 intros Room G (s & W & X & t & H & A & ->).
 destruct (pass_fee _ _ _ _ Room G H) as (d & O & F).
 destruct (full_motion _ _ _ _ O _ _ A (Lpin n) t (den R 0inf)) as (W1 & G1 & t1 & B & Path & _).
 unfold counted. rewrite view_unit by (pose proof (proj1 Room);lia).
 eexists. split;[exact Path|]. exists d,W1,G1,t1. exact (conj F (conj B eq_refl)).
Qed.
