From L3 Require lin3e27_geo lin3e302_test lin3e305_rate lin3e311_kappa lin3e311_small lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e550_scale lin3e555_order lin3e566_law lin3e586_gain lin3e586_orbit lin3e588_cost lin3e598_floor lin3e598_upper.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e305_rate lin3e311_small lin3e311_kappa.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lamT kapT lin3e305_room.row_scale.
From L3 Require Import lin3e550_scale lin3e566_law lin3e586_orbit.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_weight.childWeight thirdBase.
From L3 Require Import lin3e302_test lin3e555_order lin3e586_gain lin3e588_cost lin3e598_floor lin3e598_upper.
Local Open Scope Z_scope.
Lemma fit_initial l T V :
 2<=l -> fits_weight l T V 4 8 -> gainAt l 8 4*V<T.
Proof.
 intros L H. unfold fits_weight in H. unfold gainAt.
 change (muL l^4*l^4*V<T).
 assert (Q:0<l^4) by (apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 replace (l^4*(muL l^4*l^4*V)) with (muL l^4*(l^8*V)) by ring. exact H.
Qed.
Theorem nine_prices k :
 (7<=k)%nat -> sectionCost (firstAccount k) 9.
Proof.
 intro K. split.
 - exact (child_floor k 2 (thirdBase k) ltac:(lia)
     (next_constant k 1 ltac:(lia) (next_constant k 0 ltac:(lia) (root_constant k ltac:(lia))))
     (third_positive k K)).
 - pose proof (child_positive (PL k 3) (lamT 2) (thirdBase k) (lamT_ge 2) (third_positive k K)) as B.
   pose proof (multiplier_size 3) as W. change (4*lamT 3<=2^2432) in W.
   pose proof (lamT_ge 3) as G.
   exact (fit_initial _ _ _ G (price_small k 3 4 8 (totalR (firstAccount k)) 20000 2432
      ltac:(lia) (Z.lt_le_incl _ _ B) ltac:(lia) ltac:(lia) ltac:(lia) (account_budget k K))).
Qed.
Theorem nine_block k : (7<=k)%nat -> fitsAccount (firstAccount k) 0.
Proof.
 intro K. pose proof (nine_prices k K) as [L U]. split;[exact L|].
 rewrite <-(gain_terminal _ 0). exact U.
Qed.
