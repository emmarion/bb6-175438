From L3 Require lin3e259_index lin3e546_gate lin3e546_order.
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
From L3 Require Import lin3e259_index.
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
From L3 Require Import lin3e546_order lin3e546_gate.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem prior_limit ka Q R :
 6<=ka -> Q<=R -> rootLimit ka R -> rootLimit ka Q.
Proof.
 intros K H. induction H as [|R L IH];[auto|].
 intro X. apply IH. apply (proj2 (limit_iff ka R K)).
 apply (proj1 (limit_iff ka (S R) K)) in X.
 assert (C:markerAt 2 R<=R) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (R+1) 2);lia).
 assert (B:markerAt 2 R<=markerAt 2 (S R)<=S R) by
   (unfold markerAt;pose proof (Nat.div_mod (R+1) 2 ltac:(lia));
    pose proof (Nat.mod_upper_bound (R+1) 2 ltac:(lia));pose proof (Nat.div_mod (S R+1) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S R+1) 2 ltac:(lia));lia).
 eapply Z.le_trans;[exact (later_index ka (S R) (markerAt 2 R) K ltac:(lia))|].
 eapply Z.le_trans;[exact (older_index ka (S (S R)) (markerAt 2 R) (markerAt 2 (S R)) K ltac:(lia))|exact X].
Qed.
