From L3 Require lin3e259_index lin3e27_geo lin3e547_product.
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
From L3 Require Import lin3e259_index lin3e27_geo.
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
From L3 Require Import lin3e547_product.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition L0 := lam2.
Definition L1 := muL lam2.
Lemma rates :
 2^2303<=L0^64 /\ L0<=2^36 /\ 2^2431<=L1^64 /\ L1<=2^38.
Proof. vm_compute. repeat split;discriminate. Qed.
Lemma speed Q :
 2^(2367*Z.of_nat Q)<=increase Q^64 /\ increase Q<=2^(37*Z.of_nat Q+1).
Proof.
 set (m:=markerAt 2 Q).
 assert (M:(m<=Q /\ Q<=2*m<=Q+1)%nat).
 { unfold m,markerAt. pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)). lia. }
 destruct rates as (A & B & C & D).
 change (2^(2367*Z.of_nat Q)<=(L1^Z.of_nat m*L0^Z.of_nat (Q-m))^64 /\
   L1^Z.of_nat m*L0^Z.of_nat (Q-m)<=2^(37*Z.of_nat Q+1)).
 assert (U:0<=L0 /\ 0<=L1) by (unfold L0,L1,muL,lam2;lia).
 split.
 - rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia.
   rewrite (Z.mul_comm (Z.of_nat m) 64),(Z.mul_comm (Z.of_nat (Q-m)) 64).
   rewrite !Z.pow_mul_r by lia.
   transitivity ((2^2431)^Z.of_nat m*(2^2303)^Z.of_nat (Q-m)).
   + rewrite <-!Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
   + apply Z.mul_le_mono_nonneg;try apply Z.pow_nonneg;try apply Z.pow_le_mono_l;lia.
 - transitivity ((2^38)^Z.of_nat m*(2^36)^Z.of_nat (Q-m)).
   + apply Z.mul_le_mono_nonneg;try apply Z.pow_nonneg;try apply Z.pow_le_mono_l;lia.
   + rewrite <-!Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
