From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e573_order lin3e565_seed lin3e565_tail lin3e572_depth lin3e583_link lin3e583_depth lin3e584_row lin3e584_plan lin3e584_space lin3e584_cash lin3e584_test lin3e584_pass lin3e585_origin lin3e585_guard lin3e586_orbit lin3e588_cost.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma covered_link k I z h :
 60<=k -> 9<=h -> ready k z -> billFor k I z h ->
 beforeAlignment k z (thirdLength h) ->
 routeLink I (rowAt k z h) (rowAt k (S z) (thirdLength h)).
Proof.
 intros K H [C [A L]] [Z0 [J Q]] F.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (depth_spacing k z K Z0) as (S0 & W & _).
 pose proof (proj1 (cost_exact k z h K Z0 L) Q) as [B Y].
 pose proof (proj1 (third_tail h H)) as V.
 assert (G:priceRange (profile k z) (amount k z) (thirdLength h)).
 { split;[exact B|]. eapply Z.le_trans;[|exact Y].
   apply row_order;[exact D|exact (proj1 C)|unfold thirdDate,maxAge in *;lia]. }
 apply numeric_link. split;[exact (profile_next _ _)|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact D|]. split;[exact R|]. split;[exact (proj1 C)|].
 split;[exact (conj S0 (conj W (conj V J)))|].
 exact (proj2 (tests_exact k z _ K Z0 C)
    (proj2 (remaining_iff k z _ K Z0 C A) (conj G F))).
Qed.
Theorem advance_ready k I z h m :
 ready k z -> routeLink I (rowAt k z h) (rowAt k (S z) m) -> 0<m ->
 ready k (S z).
Proof.
 intros [C [A B]] R H.
 assert (U:1<=limit (rowAt k (S z) m)) by exact H.
 split.
 - apply (take_credit k 0 0 0 (S z)).
   + exact (route_positive _ _ _ R U (proj1 C)).
   + exact (route_aligned _ _ _ (rowIndex (S z)) R U eq_refl).
 - split;[|exact (advance_rep (accountAt k z) (rowAt k z h) (rowAt k (S z) m) I B R U)].
   exact (next_cash (rowIndex z) _ _ _ R U eq_refl A).
Qed.
