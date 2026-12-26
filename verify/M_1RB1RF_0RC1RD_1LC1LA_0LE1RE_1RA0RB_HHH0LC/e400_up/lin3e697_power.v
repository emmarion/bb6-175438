From L3 Require lin3e259_index lin3e27_geo lin3e309_factors lin3e547_product lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e259_index lin3e309_factors lin3e547_product.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque increase startMass limitMass base_power root_power lin3e546_gate.rootLimit pK lin3e35_kap.P0K.
Local Transparent increase base_power.
Local Opaque Z.pow.
Definition paired := muL lam2*lam2.
Lemma paid_pair a :
 increase (2*a)=paired^Z.of_nat a /\
 increase (S (2*a))=paired^Z.of_nat a * muL lam2.
Proof.
 assert (J:markerAt 2 (2*a)=a).
 { unfold markerAt. pose proof (Nat.div_mod (2*a+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (2*a+1) 2 ltac:(lia)). lia. }
 assert (H:markerAt 2 (S (2*a))=S a).
 { unfold markerAt. pose proof (Nat.div_mod (S (2*a)+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (2*a)+1) 2 ltac:(lia)). lia. }
 unfold increase,paired. rewrite J,H. cbv zeta.
 replace (2*a-a)%nat with a by lia. replace (S (2*a)-S a)%nat with a by lia.
 rewrite Z.pow_mul_l,Nat2Z.inj_succ,Z.pow_succ_r by lia. split;ring.
Qed.
Lemma exponent_window k C x y :
 0<=pK k -> 0<=x -> 0<=y ->
 x+207+2*Z.of_nat k<=31+pK k -> 41+pK k<=y+199+2*Z.of_nat k ->
 increase C<=2^x -> 2^y<=increase (S C) ->
 increase C*2^(207+2*Z.of_nat k)<=2^31*base_power k /\
 2^41*base_power k<=increase (S C)*2^(199+2*Z.of_nat k).
Proof.
 intros P X Y A B U V. unfold base_power. split.
 - refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ (Z.pow_nonneg 2 _ ltac:(lia)) U) _).
   rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
 - refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ (Z.pow_nonneg 2 _ ltac:(lia)) V)).
   rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
