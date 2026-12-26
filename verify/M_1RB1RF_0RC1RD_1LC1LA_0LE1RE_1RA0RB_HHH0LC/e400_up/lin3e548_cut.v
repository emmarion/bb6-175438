From L3 Require lin3e35_kap lin3e546_cut lin3e546_gate lin3e547_bounds lin3e547_product lin3e547_unit lin3e83_law.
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
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e546_gate lin3e546_cut lin3e83_law lin3e547_product lin3e547_unit lin3e547_bounds lin3e35_kap.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition firstOver k C := (forall q, q<C -> rootLimit k q) /\ ~rootLimit k C.
Theorem first_over k : 6<=k -> exists! C, firstOver k C.
Proof.
 intro K. assert (F:~rootLimit k (S (P0K k))).
 { apply late_date;[exact K|lia|unfold slow,pK;lia]. }
 assert (B:forall h, ~rootLimit k h -> exists C, firstOver k C).
 { intro h. induction h as [|h IH];intro X.
   - exists 0. split;[intros;lia|exact X].
   - destruct (Z_le_dec (increase h*startMass k) (limitMass k)) as [T|T].
     + exists (S h). split;[|exact X]. intros q Q.
       exact (prior_limit k q h K ltac:(lia) (proj2 (full_limit k h) T)).
     + apply IH. intro Y. exact (T (proj1 (full_limit k h) Y)). }
 destruct (B _ F) as (C & T). exists C. split;[exact T|].
 intros q [A U]. destruct T as [V W].
 destruct (Nat.lt_trichotomy C q) as [L|[E|G]];[exfalso;exact (W (A _ L))|exact E|exfalso;exact (U (V _ G))].
Qed.
Theorem at_cut k C q : 6<=k -> firstOver k C -> (rootLimit k q <-> q<C).
Proof.
 intros K [A F]. split;[|exact (A q)].
 intro T. destruct (lt_dec q C);[assumption|].
 exfalso. exact (F (prior_limit k C q K ltac:(lia) T)).
Qed.
