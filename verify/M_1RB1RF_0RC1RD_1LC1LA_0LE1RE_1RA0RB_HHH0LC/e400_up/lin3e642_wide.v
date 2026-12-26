From L3 Require lin3e550_first lin3e565_tail lin3e568_cut lin3e568_lead lin3e570_row lin3e584_plan lin3e584_row lin3e588_cost lin3e588_local lin3e588_part lin3e588_step lin3e591_child lin3e591_tests lin3e593_free lin3e597_cut lin3e622_link lin3e642_pay lin3e642_short.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e570_row lin3e565_tail lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e568_lead lin3e588_cost lin3e588_part lin3e588_local lin3e591_child lin3e593_free lin3e588_step lin3e622_link.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt.
From L3 Require Import lin3e642_pay.
Local Open Scope nat_scope.
Local Opaque visits_left.
From L3 Require Import lin3e642_short lin3e591_tests.
Local Open Scope nat_scope.
Lemma late_paid k a x y :
 k=a+7 -> 60<=k -> firstPrice k x -> thirdLimit k x y -> paidLink k a.
Proof.
 intros E K X Y.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 set (J:=altitude k 1+3). set (v:=visits_left (S a)).
 assert (A:billFor k J 0 v) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (fourth_cost k a x y E X Y))).
 assert (B:9<=v) by (unfold v;pose proof (left_enough (S a));lia).
 pose proof (cert_part k x y J 0 v K X Z0 D A (independent_tests k v 0 ltac:(change (0<v);lia))) as L.
 pose proof (covered_link k J 0 v K B D A (part_blocks k 0 v B L)) as G.
 unfold v in G. rewrite shrink_left in G. exact G.
Qed.
Theorem fourth_paid k a : k=a+7 -> paidLink k a.
Proof.
 intro E. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (le_dec 60 k) as [W|W].
 - exact (late_paid _ _ _ _ E W X Y).
 - exact (short_link _ _ _ _ E ltac:(lia) X Y).
Qed.
Lemma fifth_cert k a :
 localCert k 1 (visits_left a).
Proof.
 pose proof (independent_tests k (visits_left (S a)) 1) as T.
 change (0<thirdLength (visits_left (S a)) -> localCert k 1 (thirdLength (visits_left (S a)))) in T.
 rewrite shrink_left in T. apply T. pose proof (left_enough a). lia.
Qed.
Lemma late_funds k a x y :
 k=a+7 -> 60<=k -> firstPrice k x -> thirdLimit k x y ->
 forall u,u<visits_left a -> rowFund (profile k 1) (amount k 1) u.
Proof.
 intros E K X Y.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 pose proof (advance_ready k (altitude k 1+3) 0 21 3 D (proj1 (first_three k ltac:(lia))) (Nat.lt_0_succ 2)) as R.
 set (J:=altitude k 2+3). pose proof (left_enough a).
 assert (A:billFor k J 1 (visits_left a)) by (split;[lia|];split;[apply le_n|exact (fifth_cost k a x y E X Y)]).
 pose proof (cert_part k x y J 1 _ K X Z0 R A (fifth_cert k a)) as L.
 exact (part_funds k J 1 (visits_left a) K ltac:(lia) R A L).
Qed.
