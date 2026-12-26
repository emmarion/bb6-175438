From L3 Require lin3e27_geo lin3e305_room lin3e309_factors lin3e38_fin lin3e38_k2 lin3e42_fast lin3e504_band lin3e546_gate lin3e547_product lin3e547_rate lin3e547_unit lin3e83_law.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
Local Open Scope nat_scope.
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque lin3e529_rows.quote.
From L3 Require Import lin3e38_fin.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e27_geo lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e38_k2 lin3e504_band.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3e546_gate lin3e309_factors lin3e83_law lin3e547_product lin3e547_rate lin3e42_fast lin3e547_unit lin3e305_room.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma ceiling_bounds ka : (6<=ka)%nat ->
 2^31*root_power ka<=limitMass ka<=2^36*root_power ka+startMass ka.
Proof.
 intro K. pose proof (wide_size _ (proj1 (regA_PL ka 1 ltac:(lia)))) as W.
 change (2*D02K ka<=root_power ka) in W.
 pose proof (kap_all ka 0 ltac:(lia)) as B. change (0<=kap2K ka) in B.
 assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 assert (D:16<=D02K ka) by (unfold D02K;lia).
 pose proof (proj1 (due_band ka 0 K ltac:(lia))) as T. unfold lo2K in T.
 unfold limitMass,startMass,vL,lam2. rewrite E. lia.
Qed.
Local Opaque increase startMass limitMass root_power.
Theorem safe_date ka Q :
 (6<=ka)%nat -> 37*Z.of_nat Q+2*Z.of_nat ka+177<=pK ka ->
 rootLimit ka Q.
Proof.
 intros K H. destruct (initial_ratio ka K) as (U & V & P & L & X).
 apply full_limit. apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
 rewrite <-Z.mul_assoc. eapply Z.le_trans.
 - exact (Z.mul_le_mono_nonneg (increase Q) _ (startMass ka*base_power ka) _ ltac:(pose proof (lower_speed Q);
     pose proof (Z.pow_nonneg 2 (slow Q) ltac:(lia));lia) (proj2 (speed Q))
     (Z.mul_nonneg_nonneg (startMass ka) (base_power ka) ltac:(lia) ltac:(lia)) X).
 - eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_r;[lia|exact (proj1 (ceiling_bounds ka K))]].
   replace (2^31*root_power ka*base_power ka) with
     ((2^31*base_power ka)*root_power ka) by ring.
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   unfold base_power. rewrite <-!Z.pow_add_r by (unfold pK;lia).
   apply Z.pow_le_mono_r;lia.
Qed.
Theorem late_date ka Q :
 (6<=ka)%nat -> (1<=Q)%nat -> pK ka<=slow Q+2*Z.of_nat ka+162 ->
 ~rootLimit ka Q.
Proof.
 intros K D H F. apply full_limit in F.
 destruct (initial_ratio ka K) as (U & V & P & L & X).
 pose proof (lower_speed Q) as R.
 assert (A:4<=increase Q).
 { assert (4<=2^slow Q) by (change 4 with (2^2);apply Z.pow_le_mono_r;unfold slow;lia). lia. }
 assert (Y:2^37*root_power ka<=increase Q*startMass ka).
 { apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
   rewrite <- (Z.mul_assoc (increase Q)).
   eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg _ _ (2^(199+2*Z.of_nat ka)*root_power ka) _
      (Z.pow_nonneg 2 (slow Q) ltac:(lia)) R ltac:(apply Z.mul_nonneg_nonneg;
       [apply Z.pow_nonneg;lia|lia]) L)].
   replace (2^37*root_power ka*base_power ka) with
      ((2^37*base_power ka)*root_power ka) by ring.
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   unfold base_power. rewrite <-!Z.pow_add_r by (unfold pK,slow;lia).
   apply Z.pow_le_mono_r;lia. }
 pose proof (proj2 (ceiling_bounds ka K)). nia.
Qed.
