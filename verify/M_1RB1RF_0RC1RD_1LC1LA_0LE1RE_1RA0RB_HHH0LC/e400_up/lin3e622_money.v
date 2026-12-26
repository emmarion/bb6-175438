From L3 Require lin3e27_geo lin3e302_test lin3e304_many lin3e305_rate lin3e305_room lin3e311_small lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e555_order lin3e586_orbit lin3e588_cost lin3e616_budget lin3e616_child lin3e616_price.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e304_many lin3e305_room lin3e305_rate lin3e311_small.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale.
From L3 Require Import lin3e586_orbit.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e302_test lin3e555_order lin3e588_cost lin3e616_budget lin3e616_price lin3e616_child.
Local Open Scope Z_scope.
Lemma fit_three l T V :
 2<=l -> fits_weight l T V 10 20 -> gainAt l 20 10*V<T.
Proof.
 intros L H. unfold fits_weight in H. unfold gainAt.
 change (muL l^10*l^10*V<T).
 assert (Q:0<l^10) by (apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 replace (l^10*(muL l^10*l^10*V)) with (muL l^10*(l^20*V)) by ring. exact H.
Qed.
Theorem three_parent k : (7<=k)%nat -> sectionCost (firstAccount k) 21.
Proof.
 intro K. split;[exact (proj1 (parent_prices k K))|].
 pose proof (multiplier_size 3) as W. change (4*lamT 3<=2^2432) in W.
 pose proof (lamT_ge 3) as G.
 exact (fit_three _ _ _ G (price_small k 3 10 20 (totalR (firstAccount k)) 60000 2432
   ltac:(lia) (Z.lt_le_incl _ _ (account_positive k K)) ltac:(lia) ltac:(lia) ltac:(lia) (more_budget k K))).
Qed.
Lemma fit_two l T V :
 2<=l -> fits_weight l T V 1 2 -> gainAt l 2 1*V<T.
Proof.
 intros L H. unfold fits_weight in H. unfold gainAt.
 change (muL l^1*l^1*V<T).
 assert (Q:0<l^1) by (apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 replace (l^1*(muL l^1*l^1*V)) with (muL l^1*(l^2*V)) by ring. exact H.
Qed.
Lemma fit_account k i V :
 sectionCost (accountOf (PL k (S i)) (lamT i) (kapT k i) V) 1 ->
 gainAt (lamT i) 2 1*V<threshold k i ->
 sectionCost (accountOf (PL k (S i)) (lamT i) (kapT k i) V) 3.
Proof. intros H T. exact (conj (proj1 H) T). Qed.
Lemma fit_cap k i V b E :
 (7<=k)%nat -> 0<V -> 0<=b -> 4*lamT i<=2^b -> 6+2*b<=E ->
 2^E*V<=row_scale k i ->
 gainAt (lamT i) 2 1*V<threshold k i.
Proof.
 intros K B L W H U. pose proof (lamT_ge i) as G.
 exact (fit_two _ _ _ G (price_small k i 1 2 V E b ltac:(lia) (Z.lt_le_incl _ _ B)
   L (unquad _ _ G W) ltac:(change (4+2*1+b*2<=E);lia) U)).
Qed.
Theorem three_child k : (7<=k)%nat -> sectionCost (accountAt k 1) 3.
Proof.
 intro K. pose proof (child_prices k K) as C.
 rewrite child_fields in C |- *. refine (fit_account k 4 (totalR (accountAt k 1)) C _).
 pose proof (multiplier_size 4) as W. change (4*lamT 4<=2^9728) in W.
 exact (fit_cap k 4 _ 9728 29852 K (next_positive k K)
   ltac:(clear;lia) W ltac:(clear;lia) (child_budget k K)).
Qed.
