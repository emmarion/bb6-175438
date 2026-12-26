From L3 Require lin3e27_geo lin3e309_factors lin3e547_amount lin3e547_product lin3e699_pin lin3e702_case lin3e712_basis lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e309_factors lin3e547_product.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque increase startMass limitMass base_power root_power lin3e546_gate.rootLimit pK lin3e35_kap.P0K.
Local Transparent root_power.
Lemma buy_room X Y R t V :
 0<X -> 0<R -> 0<t ->
 X<=10*(1021*256*1021*(Y*(lam2*t))) ->
 2^107*Y*R<=V*X -> 13*lam2*R<=t*V.
Proof.
 intros P Q T A B. unfold lam2 in *.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
 rewrite <- (Z.mul_assoc t).
 refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ T) B)).
 replace (t*(2^107*Y*R)) with ((2^107*(Y*t))*R) by ring.
 replace (13*68317413376*R*X) with (13*68317413376*X*R) by ring.
 apply Z.mul_le_mono_nonneg_r;[lia|]. nia.
Qed.
Lemma spare_bound X Y R t V :
 0<X -> 0<R -> 0<t ->
 8*(1021*256*1021*(Y*(lam2*t)))<X ->
 V*X<=2^109*Y*R -> t*V<=66*lam2*R.
Proof.
 intros P Q T A B. unfold lam2 in *.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
 rewrite <- (Z.mul_assoc t).
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ T) B) _).
 replace (t*(2^109*Y*R)) with ((2^109*(Y*t))*R) by ring.
 replace (66*68317413376*R*X) with (66*68317413376*X*R) by ring.
 apply Z.mul_le_mono_nonneg_r;[lia|]. nia.
Qed.
From L3 Require Import lin3e712_basis lin3e702_case lin3e699_pin lin3e547_amount.
Local Open Scope Z_scope.
Local Transparent base_power pK.
Theorem money_band k q :
 (7<=k)%nat -> lowerBand k q ->
 13*lam2*root_power k<=lam2^Z.of_nat (S q)*startMass k<=66*lam2*root_power k.
Proof.
 intros K H.
 assert (P:0<base_power k) by (unfold base_power,pK;apply Z.pow_pos_nonneg;lia).
 assert (Q:0<root_power k) by (unfold root_power;apply Z.pow_pos_nonneg;lia).
 assert (T:0<lam2^Z.of_nat (S q)) by (apply Z.pow_pos_nonneg;unfold lam2;lia).
 unfold lowerBand,measured in H.
 replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) in H by lia.
 rewrite Z.pow_succ_r in H by lia.
 split.
 - exact (buy_room _ _ _ _ _ P Q T (proj2 H) (start_lower k ltac:(lia))).
 - exact (spare_bound _ _ _ _ _ P Q T (proj1 H) (proj2 (sizeStart k ltac:(lia)))).
Qed.
