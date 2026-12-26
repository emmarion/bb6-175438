From L3 Require lin3e305_room lin3e305_transfer lin3e309_factors lin3e311_bits lin3e311_small lin3e549_curve lin3e549_second lin3e565_tail lin3e566_law lin3e568_cut lin3e598_scale lin3e598_upper lin3e653_start lin3e698_rate lin3e698_scale lin3e83_law.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e83_law lin3e305_room lin3e305_transfer lin3e309_factors lin3e549_second lin3e549_curve.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque basePrice row_scale base_power root_power lin3e547_product.startMass pK lin3e39_inst.lam3 lin3e302_pure.factor.
From L3 Require Import lin3e566_law lin3e653_start.
Local Open Scope Z_scope.
Local Opaque lin3e570_row.rowPrice horizonX lin3e549_normal.accepts lin3e554_source.initialUpper.
From L3 Require Import lin3e311_bits lin3e311_small lin3e568_cut lin3e598_scale lin3e598_upper lin3e565_tail lin3e698_rate lin3e698_scale.
Local Open Scope Z_scope.
Local Transparent base_power pK.
Local Opaque thirdBase horizonY.
Lemma base_margin k x :
 (7<=k)%nat -> 0<=x -> 4+x+(587+2*Z.of_nat k)<=pK k ->
 2^(4+x)*basePrice k<=row_scale k 1.
Proof.
 intros K X H. pose proof (proj2 (second_band k ltac:(lia))) as B.
 unfold base_power in B. rewrite (Z.pow_add_r 2 4 x),<-Z.mul_assoc by lia.
 exact (below_rate _ _ (pK k) (587+2*Z.of_nat k) x (2^x)
    (Z.lt_le_incl _ _ (base_positive k ltac:(lia))) (Z.lt_le_incl _ _ (scale_pos k 1))
    ltac:(unfold pK;lia) ltac:(lia) X B (Z.le_refl _) H).
Qed.
Lemma third_safe k h :
 (7<=k)%nat -> 2479+2*Z.of_nat k+597*Z.of_nat h<=pK k ->
 thirdOK k h.
Proof.
 intros K H. set (E:=4+597*Z.of_nat h).
 refine (price_small k 2 (h/2) h (thirdBase k) E 596 ltac:(lia)
    (Z.lt_le_incl _ _ (third_positive k K)) ltac:(lia) (proj2 visit_bits) _ _).
 - unfold E. pose proof (Nat.Div0.mul_div_le h 2). lia.
 - refine (child_scale k 1 E (basePrice k)
     (Z.lt_le_incl _ _ (base_positive k ltac:(lia))) ltac:(unfold E;lia) _).
   change (2^(E+1884+4)*basePrice k<=row_scale k 1).
   replace (E+1884+4) with (4+(E+1884)) by ring.
   apply base_margin;unfold E;lia.
Qed.
Theorem third_end k h :
 (7<=k)%nat -> thirdLength (horizonX k)=S h ->
 2479+2*Z.of_nat k+597*Z.of_nat h<=pK k ->
 horizonY k=S h.
Proof.
 intros K E B. destruct (computed_third k K) as (_ & L & A).
 assert (T:(h<horizonY k)%nat) by (apply (proj1 (A h ltac:(lia)));exact (third_safe _ _ K B)).
 lia.
Qed.
