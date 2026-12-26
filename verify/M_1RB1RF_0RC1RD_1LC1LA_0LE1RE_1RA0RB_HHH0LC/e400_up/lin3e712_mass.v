From L3 Require lin3e223_place lin3e227_upper lin3e27_geo lin3e309_factors lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e547_product lin3e550_scale lin3e699_pin lin3e702_case lin3e712_basis lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e83_law lin3e223_place lin3e227_upper lin3e309_factors lin3e547_product lin3e550_scale.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque increase startMass limitMass base_power root_power lin3e546_gate.rootLimit pK lin3e35_kap.P0K.
Local Transparent root_power.
Lemma toll_cap k :
 (7<=k)%nat ->
 vL lam2 (kap2K k) (tollL (upperP k))<=12*lam2*root_power k.
Proof.
 intro K. pose proof (root_constant k ltac:(lia)) as B.
 change (kap2K k<=lam2*root_power k) in B.
 pose proof (regPL k 1 ltac:(lia)) as H. change (RegSz (upperP k)) in H.
 unfold vL,tollL. rewrite (UK_R _ H).
 pose proof (L_A _ H). unfold lam2,root_power in *. lia.
Qed.
Lemma buy_zero X Y R t V :
 0<X -> 0<R -> 0<t ->
 X<=10*(1021*256*1021*(Y*(lam2*t))) ->
 2^107*Y*R<=V*X -> 12*lam2*R<=t*V.
Proof.
 intros P Q T A B. unfold lam2 in *.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
 rewrite <- (Z.mul_assoc t).
 refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ T) B)).
 replace (t*(2^107*Y*R)) with ((2^107*(Y*t))*R) by ring.
 replace (12*68317413376*R*X) with (12*68317413376*X*R) by ring.
 apply Z.mul_le_mono_nonneg_r;[lia|]. nia.
Qed.
From L3 Require Import lin3e712_basis lin3e702_case lin3e699_pin.
Local Open Scope Z_scope.
Local Transparent base_power pK.
Theorem lower_payment k q :
 (7<=k)%nat -> lowerBand k q ->
 vL lam2 (kap2K k) (tollL (upperP k))<=lam2^Z.of_nat (S q)*startMass k.
Proof.
 intros K H.
 refine (Z.le_trans _ _ _ (toll_cap k K) _).
 refine (buy_zero _ _ _ _ _ _ _ _ _ (start_lower k ltac:(lia))).
 - unfold base_power,pK. apply Z.pow_pos_nonneg;lia.
 - unfold root_power. apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;unfold lam2;lia.
 - unfold lowerBand,measured in H. destruct H as [_ A].
   replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) in A by lia.
   rewrite Z.pow_succ_r in A by lia. exact A.
Qed.
