From L3 Require lin3e27_geo lin3e309_factors lin3e547_amount lin3e547_product lin3e547_rate lin3e83_law.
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
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e27_geo.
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
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e309_factors lin3e83_law lin3e547_product lin3e547_amount lin3e547_rate.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque startMass limitMass.
Definition slow Q := 2367*Z.of_nat Q/64.
Lemma lower_speed Q : 2^slow Q<=increase Q.
Proof.
 assert (P:0<increase Q).
 { unfold increase. apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;unfold muL,lam2;lia. }
 apply Z.le_ngt. intro E.
 pose proof (Z.pow_lt_mono_l (increase Q) (2^slow Q) 64 ltac:(lia) ltac:(lia)) as T.
 refine (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ _ T)).
 rewrite <-Z.pow_mul_r by (unfold slow;lia).
 eapply Z.le_trans;[|exact (proj1 (speed Q))]. apply Z.pow_le_mono_r;unfold slow;lia.
Qed.
Lemma initial_ratio ka : (6<=ka)%nat ->
 let X:=root_power ka in let B:=base_power ka in
 0<X /\ 0<B /\ 0<startMass ka /\
 2^(199+2*Z.of_nat ka)*X<=startMass ka*B<=2^(207+2*Z.of_nat ka)*X.
Proof.
 intros K X B. assert (U:0<X) by (unfold X,root_power;apply Z.pow_pos_nonneg;lia).
 assert (V:0<B) by (unfold B,base_power,pK;apply Z.pow_pos_nonneg;lia).
 pose proof (firstY ka) as [A C].
 destruct (sizeStart ka K) as [L H]. fold X B in L,H.
 assert (D:2^(199+2*Z.of_nat ka)*X<=startMass ka*B).
 { eapply Z.le_trans;[|exact L]. apply Z.mul_le_mono_nonneg_r;[lia|].
   replace (199+2*Z.of_nat ka) with (105+(2*Z.of_nat ka+94)) by lia.
   rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_l;lia. }
 split;[exact U|]. split;[exact V|]. split.
 - pose proof (Z.pow_pos_nonneg 2 (199+2*Z.of_nat ka) ltac:(lia) ltac:(lia)). nia.
 - split;[exact D|]. eapply Z.le_trans;[exact H|]. apply Z.mul_le_mono_nonneg_r;[lia|].
   replace (207+2*Z.of_nat ka) with (109+(2*Z.of_nat ka+98)) by lia.
   rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
