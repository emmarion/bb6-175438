From L3 Require lin3e305_room lin3e305_transfer lin3e309_factors lin3e39_inst lin3e41_tow lin3e437_six lin3e549_curve lin3e550_gain lin3e554_source lin3e555_order lin3e566_law lin3e573_order lin3e596_price lin3e698_cut lin3e698_rate lin3e698_scale lin3e726_cap lin3e83_law lin3e9_unit.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e39_inst lin3e41_tow lin3e83_law lin3e305_room lin3e305_transfer lin3e309_factors lin3e549_curve lin3e550_gain lin3e555_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e549_second.basePrice row_scale base_power root_power lin3e547_product.startMass pK lam3 lin3e302_pure.factor.
From L3 Require Import lin3e437_six lin3e554_source lin3e566_law lin3e596_price lin3e698_cut.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e549_normal.accepts initialUpper.
From L3 Require Import lin3e698_rate lin3e698_scale lin3e573_order lin3e9_unit lin3e726_cap.
Local Open Scope Z_scope.
Local Opaque lin3e668_law.finalCall.
Local Transparent pK base_power.
Lemma price_low k u j x :
 (7<=k)%nat -> 0<=x -> 4+x+(587+2*Z.of_nat k)<=pK k ->
 (j<=u)%nat -> gainAt lam3 u j<=2^x ->
 valueAt (secondD k) (initialUpper k) u j<=AP (dP (secondD k)).
Proof.
 intros K X H J G.
 pose proof (proj2 (second_band k ltac:(lia))) as B. unfold base_power in B.
 pose proof (below_rate _ _ (pK k) (587+2*Z.of_nat k) _ _ (Z.lt_le_incl _ _ (base_positive k ltac:(lia)))
   (Z.lt_le_incl _ _ (scale_pos k 1)) ltac:(unfold pK;lia) (Z.add_nonneg_nonneg 587 (2*Z.of_nat k) ltac:(lia) ltac:(lia))
   X B G H) as L.
 refine (Z.le_trans _ (dM (secondD k)) _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (second_ready k K))))))).
 unfold valueAt. rewrite scale3_here,offset3_here.
 apply (proj2 (regular_prices k u j ltac:(lia))).
 apply small_test;[exact (proj1 high_scale)|exact J|].
 pose proof (threshold_room k 1 ltac:(lia)). lia.
Qed.
