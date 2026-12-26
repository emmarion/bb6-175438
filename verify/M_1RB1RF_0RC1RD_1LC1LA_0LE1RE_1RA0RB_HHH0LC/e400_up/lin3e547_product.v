From L3 Require lin3e259_index lin3e27_geo lin3e38_fin lin3e38_k2 lin3e504_hist lin3e546_gate.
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
From L3 Require Import lin3e38_fin lin3e504_hist.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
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
From L3 Require Import lin3e38_k2 lin3e504_hist.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3e546_gate.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition startMass ka := vL lam2 (kap2K ka) (due ka 0).
Definition limitMass ka := vL lam2 (kap2K ka) (M2K ka).
Definition increase Q :=
 let m:=markerAt 2 Q in muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m).
Theorem full_limit ka Q :
 rootLimit ka Q <-> increase Q * startMass ka<=limitMass ka.
Proof.
 unfold rootLimit,increase,startMass,limitMass. cbv zeta.
 set (m:=markerAt 2 Q).
 assert (H:(m<=Q)%nat) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 replace (lam2^Z.of_nat Q) with (lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)).
 2:{ rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 set (t:=vL lam2 (kap2K ka) (due ka 0)).
 replace (muL lam2^Z.of_nat m*(lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t))
    with (lam2^Z.of_nat m*(muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t)) by ring.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia). reflexivity.
Qed.
