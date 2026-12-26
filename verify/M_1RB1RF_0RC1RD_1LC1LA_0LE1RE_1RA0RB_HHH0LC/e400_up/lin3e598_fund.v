From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e39_inst lin3e41_tow lin3e573_order lin3e579_class lin3e570_row lin3e579_age lin3e573_scan lin3e42_fast lin3e565_tail lin3e579_late lin3e579_tower lin3e267_class lin3e38_lvl lin3e267_landing lin3e572_depth lin3e579_capital lin3e578_four lin3e573_guard lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e586_gain lin3e586_orbit lin3e597_cut lin3e597_link lin3e598_band lin3e598_upper lin3e40_w4 lin3e568_lead lin3e598_cash lin3e588_cost lin3e588_part lin3e588_local lin3e591_child lin3e593_free.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma row_band a d r h p :
 LvD d -> dlo d=(9*Z.of_nat (dP d)+111)%Z -> dM d=ceiling (dP d) ->
 represents a (rowDataOf d r h p) -> fitsAccount a 0 -> (0<=totalR a)%Z ->
 priceRange d r 0 /\ (0<=capital d r)%Z.
Proof.
 intros D J M (P & L & C & E) F B. unfold fitsAccount in F.
 rewrite P,L,C,E in F. rewrite E in B.
 exact (conj (proj2 (scalar_prices d r 0 D J M) F) B).
Qed.
Lemma fourth_band k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 priceRange (profile k 0) (amount k 0) 0 /\ (0<=capital (profile k 0) (amount k 0))%Z.
Proof.
 intros K X Y. pose proof (fourth_account k x y K X Y) as A.
 rewrite <-(initial_plan k y 0 0) in A.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 exact (row_band _ (profile k 0) (amount k 0) (thirdLength y) (nextHeight k) D
   (profile_low k 0) eq_refl A (nine_block k K)
   (Z.lt_le_incl _ _ (child_positive (PL k 3) (lamT 2) _ (lamT_ge 2) (third_positive k K)))).
Qed.
Lemma first_aligned k x y :
 7<=k -> k+12<=96 -> firstPrice k x -> thirdLimit k x y ->
 forall u,u<=8 -> rowFund (profile k 0) (amount k 0) u.
Proof.
 intros K W X Y u U. destruct (fourth_band k x y K X Y) as [F B].
 pose proof (regular_third_link k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (H:1<=limit (fourthData k y)) by
    (change (1<=thirdLength y);pose proof (regular_span k x y K X Y);lia).
 pose proof (cash_aligned _ _ _ 2 T H eq_refl ltac:(change (S (k+11)<=96);lia)) as A.
 rewrite <-(initial_plan k y 0 0) in A. cbv beta iota zeta delta [desc base planned] in A.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 assert (R:RegA (dP (profile k 0))) by exact (regA_PL k 4 ltac:(lia)).
 apply (fund_range _ _ 0 u D R B F U).
 apply (aligned_tests _ _ 0 u D eq_refl R B F U).
 assert (Q:compatible (profile k 0)).
 { rewrite profile_zero. exact (generated_class k 2 (rowClass 0) (k+11) 0 0 0 ltac:(lia) (bound5 k ltac:(lia))). }
 apply (proj2 (youngest _ (amount k 0) u D Q)).
 exact (age_grows _ _ 0 _ (Nat.le_0_l _) A).
Qed.
Theorem first_funded k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 forall u,u<=8 -> rowFund (profile k 0) (amount k 0) u.
Proof.
 intros K X Y u U.
 destruct (le_dec (k+12) 96) as [S0|S0];[exact (first_aligned k x y K S0 X Y u U)|].
 assert (T:60<=k) by lia.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x T X);lia).
 pose proof (ready_root k x y T X Z0) as D.
 set (J:=altitude k 1+3).
 assert (A:billFor k J 0 9) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (nine_prices k K))).
 pose proof (cert_part k x y J 0 9 T X Z0 D A (independent_tests k 9 0 (Nat.lt_0_succ 8))) as L.
 exact (part_funds k J 0 9 T ltac:(lia) D A L u ltac:(lia)).
Qed.
