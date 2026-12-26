From L3 Require lin3e550_first lin3e565_tail lin3e583_depth lin3e584_plan lin3e584_row lin3e585_origin lin3e588_cost lin3e597_cut lin3e598_fund lin3e599_bill lin3e616_small lin3e642_pay lin3e642_wide.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e565_tail lin3e583_depth lin3e584_row lin3e584_plan lin3e585_origin lin3e588_cost lin3e598_fund lin3e599_bill lin3e616_small lin3e642_pay lin3e642_wide.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
From L3 Require Import lin3e550_first lin3e597_cut.
Local Open Scope nat_scope.
Lemma first_ready k a : k=a+7 -> ready k 1.
Proof.
 intro E. assert (K:7<=k) by lia.
 destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (fourth_paid k a E) as L.
 assert (U:1<=visits_left a) by (pose proof (left_enough a);lia).
 split;[exact (credit_one k 0 _ _ _ (proj2 (fourth_band k x y K X Y)) L U)|].
 split;[|exact (link_next k 0 _ _ _ (start_link k x y K X Y) L U)].
 pose proof (digits_four k x y _ K X Y (le_n _)) as D.
 rewrite <-(initial_plan k y 0 0) in D.
 exact (next_cash (rowIndex 0) _ _ _ L U eq_refl D).
Qed.
Definition fundedPlan k y z :=
 rowAt k z (match z with 0=>thirdLength y | S _=>visits_left (k-6-z) end).
Lemma first_link k a y I :
 k=a+7 -> visits_left (S a)<=thirdLength y -> altitude k 1+3<=I ->
 routeLink I (fundedPlan k y 0) (fundedPlan k y 1).
Proof.
 intros K Y B. unfold fundedPlan. replace (k-6-1) with a by lia.
 destruct (fourth_paid k a K) as (X & V & H & R & P & M & D & F & G & _).
 split;[exact X|]. split;[exact V|]. split;[exact H|]. split;[exact R|].
 split;[exact P|]. split;[exact M|]. split;[exact D|]. split;[exact F|].
 split;[exact G|]. split;[rewrite last_age in Y;exact Y|exact B].
Qed.
