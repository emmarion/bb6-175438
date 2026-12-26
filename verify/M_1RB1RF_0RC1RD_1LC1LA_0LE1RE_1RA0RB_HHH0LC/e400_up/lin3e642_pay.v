From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e565_tail lin3e267_class lin3e550_first lin3e584_row lin3e584_plan lin3e586_orbit lin3e597_cut lin3e588_cost lin3e598_fund lin3e573_order lin3e641_band lin3e641_begin lin3e641_seed lin3e622_link lin3e616_exact lin3e616_small lin3e537_cross.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount altitude bound_age accountAt.
Local Transparent bound_age.
Definition visits_left a := S (bound_age a).
Lemma last_age a : visits_left (S a)=thirdDate (visits_left a).
Proof. unfold visits_left,thirdDate. cbn [bound_age]. lia. Qed.
Lemma left_enough a : 10<=visits_left a.
Proof. unfold visits_left. induction a;cbn [bound_age];lia. Qed.
Lemma shrink_left a : thirdLength (visits_left (S a))=visits_left a.
Proof.
 rewrite last_age. unfold thirdLength,thirdDate. replace (9+4*visits_left a-9) with (visits_left a*4) by lia.
 apply Nat.div_mul;lia.
Qed.
Lemma upper_range k a x y :
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 priceRange (profile k 0) (amount k 0) (visits_left a).
Proof.
 intros E X Y. assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 split;[exact (proj1 (proj1 (fourth_band k x y ltac:(lia) X Y)))|].
 apply (credit_high k 3 _ _ (S a) _ ltac:(lia) (fourth_credit k a E) D eq_refl).
 unfold maxAge,visits_left. cbn [bound_age]. lia.
Qed.
Lemma fourth_cost k a x y :
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 sectionCost (accountAt k 0) (visits_left (S a)).
Proof.
 intros E X Y. pose proof (start_link k x y ltac:(lia) X Y) as T.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 apply (proj2 (exact_when_valid _ _ _ D T)).
 replace (visits_left (S a)-1) with (maxAge (visits_left a)) by (rewrite last_age;unfold thirdDate,maxAge;lia).
 exact (upper_range k a x y E X Y).
Qed.
Lemma fifth_cost k a x y :
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 sectionCost (accountAt k 1) (visits_left a).
Proof.
 intros E X Y. destruct (first_three k ltac:(lia)) as (L & _ & _ & F).
 pose proof (F 0 ltac:(lia)) as B. pose proof (proj1 (proj1 B)) as D.
 pose proof (link_next k 0 21 3 _ (start_link k x y ltac:(lia) X Y) L ltac:(lia)) as T.
 apply (proj2 (exact_when_valid _ _ _ D T)).
 split;[exact (proj1 (proj1 (lone_range _ _ B)))|].
 exact (credit_high k 4 _ _ a (visits_left a-1) ltac:(lia) (fifth_credit k a E) D eq_refl ltac:(unfold visits_left;lia)).
Qed.
