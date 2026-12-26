From L3 Require lin3e270_range lin3e41_tow lin3e42_fast lin3e550_first lin3e570_row lin3e579_age lin3e579_class lin3e579_speed lin3e579_tower lin3e581_range lin3e584_plan lin3e584_row lin3e584_test lin3e586_orbit lin3e587_inside lin3e588_cost lin3e597_cut lin3e598_fund lin3e616_exact lin3e616_small lin3e622_early lin3e622_link lin3e642_pay lin3e642_wide.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e579_class lin3e570_row lin3e579_age lin3e42_fast lin3e579_speed lin3e579_tower lin3e270_range lin3e581_range lin3e550_first lin3e584_row lin3e584_plan lin3e586_orbit lin3e597_cut lin3e588_cost lin3e598_fund lin3e622_link lin3e616_exact lin3e616_small lin3e587_inside.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount altitude lin3e641_seed.bound_age accountAt.
From L3 Require Import lin3e642_pay lin3e622_early.
Local Open Scope nat_scope.
Local Opaque visits_left.
From L3 Require Import lin3e642_wide lin3e584_test.
Local Open Scope nat_scope.
Lemma use_full k z h :
 LvD (profile k z) -> RegA (dP (profile k z)) -> dent (profile k z)=false ->
 compatible (profile k z) -> initialCredit k z -> S (dh (profile k z))<=speed (rowIndex z)*3 ->
 linked k z -> sectionCost (accountAt k z) h -> forall u,u<h -> rowFund (profile k z) (amount k z) u.
Proof.
 intros D R E Q [B Age] T C Cost u H.
 pose proof (proj1 (exact_when_valid k z h D C) Cost) as F.
 apply (fund_inside _ _ (h-1) u D R B F ltac:(lia)).
 apply (aligned_inside _ _ (h-1) u D E R B F ltac:(lia)).
 exact (proj2 (youngest _ _ u D Q) (age_grows _ _ 0 _ (Nat.le_0_l _) (Age T))).
Qed.
Local Transparent profile.
Theorem short_funds k a x y :
 k=a+7 -> k<60 -> firstPrice k x -> thirdLimit k x y -> extendedLink k ->
 forall u,u<visits_left a ->
 rowFund (profile k 1) (amount k 1) u.
Proof.
 intros E W X Y Link. assert (K:7<=k) by lia.
 apply (use_full k 1 (visits_left a) (young_ok k K) (regA_PL k 5 ltac:(lia)) eq_refl).
 - unfold profile. apply generated_class;[lia|].
   pose proof (proj1 (young_width k K)) as J. unfold childH in J. lia.
 - exact (credit_one k 0 21 3 _ (proj2 (fourth_band k x y K X Y)) Link ltac:(lia)).
 - change (S (span k (rowIndex 1))<=192). unfold span,rowIndex. lia.
 - exact (link_next k 0 21 3 _ (start_link k x y K X Y) Link ltac:(lia)).
 - exact (fifth_cost k a x y E X Y).
Qed.
Theorem fifth_paid k a :
 k=a+7 -> forall u,u<visits_left a -> rowFund (profile k 1) (amount k 1) u.
Proof.
 intro E. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (le_dec 60 k) as [W|W].
 - exact (late_funds k a x y E W X Y).
 - exact (short_funds k a x y E ltac:(lia) X Y (proj1 (first_three k ltac:(lia)))).
Qed.
