From L3 Require lin3e203_ret lin3e213_train lin3e216_room lin3e279_rows lin3e366_train lin3e529_join lin3e529_rows lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e279_rows lin3e203_ret lin3e366_train lin3e216_room lin3e93_sweep.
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
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi p4.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
From L3 Require Import lin3e529_rows lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque quote.
From L3 Require Import lin3e529_join lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin quote lin3e258_forecast.forecast.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e229_hit.hitY.
From L3 Require Import lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition creditAt i z f := (3*p4 i-2*power z<=Z.of_nat f)%Z.
Lemma growth z w : z<w -> (4*power z<=power w)%Z.
Proof.
 intro H. unfold power. rewrite <-!p4_eq,<-fourS. apply compare_p4. lia.
Qed.
Theorem spend i z w f :
 z<w -> w+3<=i -> creditAt i z f ->
 (2*power w<=Z.of_nat f)%Z /\
 forall g, (Z.of_nat f-power w<=Z.of_nat g)%Z -> creditAt i w g.
Proof.
 intros L A C. unfold creditAt in *.
 pose proof (growth _ _ L). pose proof (four_pos (z+3)).
 pose proof (compare_p4 _ _ A). unfold power in *. rewrite <-!p4_eq in *. split;[lia|intros;lia].
Qed.
Theorem credit_back i z e ds ss r f :
 z<sizeD (child_size ds) (e-2) ->
 creditAt i z f -> fundedResult ds ss r e ->
 let cost:=snd (quote ds ss r e) in
 creditAt i (sizeD (child_size ds) (e-2)) (Z.to_nat (Z.of_nat f-cost)).
Proof.
 intros H C (_ & _ & U) cost.
 unfold creditAt in *. pose proof (growth _ _ H).
 pose proof (four_pos (z+3)). unfold power in *. rewrite <-!p4_eq in *.
 pose proof (Z2Nat.id (Z.of_nat f-cost)). fold cost in U. lia.
Qed.
