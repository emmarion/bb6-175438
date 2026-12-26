From L3 Require lin3e41_tow lin3e521_scale lin3e550_first lin3e570_row lin3e572_depth lin3e573_order lin3e584_plan lin3e584_row lin3e585_age lin3e585_origin lin3e588_cost lin3e597_cut lin3e598_fund lin3e599_bill lin3e616_small lin3e622_early lin3e622_late lin3e622_small.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e572_depth lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e588_cost lin3e598_fund lin3e599_bill lin3e616_small lin3e622_early lin3e622_late lin3e622_small lin3e585_origin lin3e585_age lin3e521_scale lin3e570_row lin3e573_order.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice lin3e570_ready.childClock profile amount lin3e229_hit.hitY lin3e229_hit.hitValue.
Definition threeReady k :=
 extendedLink k /\ startDigits k 1 /\
 (0<=capital (profile k 1) (amount k 1))%Z /\
 (forall u,u<3 -> rowFund (profile k 1) (amount k 1) u).
Lemma ready_link k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y -> extendedLink k ->
 (forall u,u<3 -> rowFund (profile k 1) (amount k 1) u) -> threeReady k.
Proof.
 intros K X Y L F.
 pose proof (digits_four k x y _ K X Y (le_n _)) as Digit. rewrite <-(initial_plan k y 0 0) in Digit.
 split;[exact L|]. split.
 - exact (next_cash 2 _ _ _ L (le_S _ _ (le_S _ _ (le_n 1))) eq_refl Digit).
 - exact (conj (proj1 (credit_one k 0 21 3 _ (proj2 (fourth_band k x y K X Y)) L ltac:(lia))) F).
Qed.
Theorem first_three k : 7<=k -> threeReady k.
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (le_dec 60 k) as [W|W].
 - pose proof (late_more k x y W X Y) as L.
   exact (ready_link _ _ _ K X Y L (large_three k x y W X Y L)).
 - assert (H:k<60) by lia. pose proof (early_more k x y K H X Y) as L.
   exact (ready_link _ _ _ K X Y L (small_three k x y K H X Y L)).
Qed.
Lemma child_spacing k : extendedLink k -> spacing (dP (profile k 1)) (altitude k 1).
Proof.
 intros ((E & _) & _ & H & _ & S0 & W & _). change (spacing (dP (desc (rowAt k 1 3))) (height (rowAt k 1 3))). rewrite E,H.
 exact (proj2 (proj2 (spacing_step _ _ S0)) W).
Qed.
