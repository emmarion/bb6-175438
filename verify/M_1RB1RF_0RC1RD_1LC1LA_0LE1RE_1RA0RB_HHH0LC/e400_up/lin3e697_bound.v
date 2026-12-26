From L3 Require lin3e223_place lin3e227_upper lin3e27_geo lin3e309_factors lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e546_gate lin3e547_bounds lin3e547_product lin3e547_unit lin3e550_scale.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e223_place lin3e227_upper lin3e309_factors lin3e546_gate lin3e547_product lin3e547_unit lin3e547_bounds lin3e550_scale.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque increase startMass limitMass base_power root_power rootLimit lin3e83_law.pK lin3e35_kap.P0K.
Lemma root_upper k q :
 (7<=k)%nat -> 0<=increase q ->
 increase q * 2^(207+2*Z.of_nat k)<=2^31*base_power k -> rootLimit k q.
Proof.
 intros K A B. destruct (initial_ratio k ltac:(lia)) as (X & U & _ & _ & E).
 apply (proj2 (full_limit k q)). refine (Z.le_trans _ _ _ _ (proj1 (ceiling_bounds k ltac:(lia)))).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ U)).
 rewrite <-Z.mul_assoc.
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ A E) _).
 rewrite Z.mul_assoc. rewrite <- (Z.mul_assoc (2^31)), (Z.mul_comm (root_power k)), Z.mul_assoc.
 exact (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ X) B).
Qed.
Lemma root_lower k q :
 (7<=k)%nat -> 0<=increase q ->
 2^41*base_power k<=increase q*2^(199+2*Z.of_nat k) ->
 2^41*root_power k<=increase q*startMass k.
Proof.
 intros K A B. destruct (initial_ratio k ltac:(lia)) as (X & U & _ & E & _).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ U)).
 rewrite <- (Z.mul_assoc (increase q)).
 refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ A E)).
 rewrite <- (Z.mul_assoc (2^41)), (Z.mul_comm (root_power k)), !Z.mul_assoc.
 exact (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ X) B).
Qed.
Local Transparent root_power.
Lemma full_cost k :
 (7<=k)%nat ->
 vL lam2 (kap2K k) (tollL (upperP k))<=2^41*root_power k.
Proof.
 intro K. pose proof (root_constant k ltac:(lia)) as B.
 change (kap2K k<=lam2*root_power k) in B.
 pose proof (regPL k 1 ltac:(lia)) as H. change (RegSz (upperP k)) in H.
 unfold vL,tollL. rewrite (UK_R _ H).
 pose proof (L_A _ H). unfold lam2,root_power in *. lia.
Qed.
