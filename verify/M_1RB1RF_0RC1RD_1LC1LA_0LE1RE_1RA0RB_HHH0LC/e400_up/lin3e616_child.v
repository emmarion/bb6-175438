From L3 Require lin3e27_geo lin3e302_test lin3e304_many lin3e305_rate lin3e305_room lin3e311_kappa lin3e311_small lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_fin lin3e550_scale lin3e555_order lin3e586_orbit lin3e588_cost lin3e598_floor lin3e598_scale lin3e598_upper lin3e616_budget.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e304_many lin3e305_room lin3e305_rate lin3e311_small lin3e311_kappa.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale.
From L3 Require Import lin3e550_scale lin3e586_orbit lin3e598_scale.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e302_test lin3e555_order lin3e588_cost lin3e598_floor lin3e598_upper lin3e616_budget.
Local Open Scope Z_scope.
Lemma account_positive k : (7<=k)%nat -> 0<totalR (firstAccount k).
Proof.
 intro K. exact (child_positive (PL k 3) (lamT 2) _ (lamT_ge 2) (third_positive k K)).
Qed.
Lemma child_budget k : (7<=k)%nat ->
 2^29852*totalR (accountAt k 1)<=row_scale k 4.
Proof.
 intro K. exact (child_scale k 3 29852 (totalR (firstAccount k))
    (Z.lt_le_incl _ _ (account_positive k K)) ltac:(lia) (more_budget k K)).
Qed.
Lemma zero_gain l T V : fits_weight l T V 0 0 -> gainAt l 0 0*V<T.
Proof.
 unfold fits_weight,gainAt. change (1*(1*V)<1*T -> 1*1*V<T). lia.
Qed.
Lemma child_fields k :
 accountAt k 1=accountOf (PL k 5) (lamT 4) (kapT k 4) (totalR (accountAt k 1)).
Proof. rewrite (lamT_S 3),(kapT_S k 3). reflexivity. Qed.
Lemma unquad l b : 2<=l -> 4*l<=b -> l<=b.
Proof. lia. Qed.
Lemma next_positive k : (7<=k)%nat -> 0<totalR (accountAt k 1).
Proof. intro K. exact (child_positive (PL k 4) (lamT 3) _ (lamT_ge 3) (account_positive k K)). Qed.
Lemma zero_fit k i V E b :
 (7<=k)%nat -> 0<V -> 0<=b -> 4*lamT i<=2^b -> 4<=E ->
 2^E*V<=row_scale k i ->
 gainAt (lamT i) 0 0*V<threshold k i.
Proof.
 intros K B L W H U.
 exact (zero_gain _ _ _ (price_small k i 0 0 V E b ltac:(lia) (Z.lt_le_incl _ _ B)
   L (unquad _ _ (lamT_ge i) W) ltac:(change (4+2*0+b*0<=E);lia) U)).
Qed.
Lemma single_price k i V :
 vL (lamT i) (kapT k i) (9*Z.of_nat (PL k (S i))+111)<=V ->
 gainAt (lamT i) 0 0*V<threshold k i ->
 sectionCost (accountOf (PL k (S i)) (lamT i) (kapT k i) V) 1.
Proof. intros H T. exact (conj H T). Qed.
Lemma child_cap k : (7<=k)%nat ->
 gainAt (lamT 4) 0 0*totalR (accountAt k 1)<threshold k 4.
Proof.
 intro K.
 pose proof (multiplier_size 4) as W. change (4*lamT 4<=2^9728) in W.
   assert (L:0<=9728) by (clear;lia). assert (H:4<=29852) by (clear;lia).
   pose proof (zero_fit k 4 (totalR (accountAt k 1)) 29852 9728 K (next_positive k K)
     L W H (child_budget k K)) as Fit.
   exact Fit.
Qed.
Theorem child_prices k : (7<=k)%nat -> sectionCost (accountAt k 1) 1.
Proof.
 intro K. pose proof (account_positive k K) as B. rewrite child_fields. apply (single_price k 4 _).
 - exact (child_floor k 3 (totalR (firstAccount k)) ltac:(lia)
     (next_constant k 2 ltac:(lia) (next_constant k 1 ltac:(lia)
       (next_constant k 0 ltac:(lia) (root_constant k ltac:(lia))))) B).
 - exact (child_cap k K).
Qed.
