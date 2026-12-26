From L3 Require lin3e223_place lin3e227_upper lin3e27_geo lin3e305_room lin3e309_factors lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e547_product lin3e555_order lin3e702_case lin3e712_mass lin3e715_narrow lin3e9_unit.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e223_place lin3e227_upper lin3e305_room lin3e309_factors lin3e547_product lin3e555_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque increase startMass limitMass base_power root_power lin3e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
Local Transparent root_power.
From L3 Require Import lin3e702_case lin3e712_mass lin3e715_narrow lin3e9_unit.
Local Open Scope Z_scope.
Local Transparent root_power.
Lemma limit_floor k :
 (7<=k)%nat ->
 13*lam2*root_power k<=2*vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intro K. pose proof (kap_all k 0 ltac:(lia)) as B. change (0<=kap2K k) in B.
 pose proof (regPL k 1 ltac:(lia)) as R. change (RegSz (upperP k)) in R.
 rewrite (AP_R _ R). pose proof (L_A _ R). pose proof (n_A _ R).
 pose proof (lin3e38_sz.A_big _ R). unfold vL,root_power,lam2. lia.
Qed.
Lemma gap_factor q j V :
 (j<=q)%nat ->
 lam2^(Z.of_nat j+1)*(gainAt lam2 q j*V)=
 muL lam2^Z.of_nat j*(lam2^Z.of_nat (S q)*V).
Proof.
 intro J. unfold gainAt.
 replace (Z.of_nat (S q)) with (Z.of_nat j+1+Z.of_nat (q-j)) by lia.
 rewrite (Z.pow_add_r lam2 (Z.of_nat j+1)) by lia. ring.
Qed.
Lemma marker_bracket k q :
 (7<=k)%nat -> lowerBand k q -> (18<=q)%nat ->
 gainAt lam2 q 17*startMass k<=vL lam2 (kap2K k) (AP (upperP k)) /\
 vL lam2 (kap2K k) (tollL (upperP k))<=gainAt lam2 q 18*startMass k.
Proof.
 intros K H L. destruct (narrow_band _ _ K H) as (A & B).
 pose proof (limit_floor k K) as D. pose proof (toll_cap k K) as C.
 assert (R:0<=root_power k) by (unfold root_power;apply Z.pow_nonneg;lia).
 split.
 - apply (proj2 (Z.mul_le_mono_pos_l _ _ (lam2^(Z.of_nat 17+1)) ltac:(vm_compute;reflexivity))).
   rewrite gap_factor by lia.
   refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ (muL lam2^Z.of_nat 17) ltac:(vm_compute;discriminate) B) _).
   clear - R D.
   let a:=eval vm_compute in (muL lam2^Z.of_nat 17) in
    change (muL lam2^Z.of_nat 17) with a.
   let b:=eval vm_compute in (lam2^(Z.of_nat 17+1)) in
    change (lam2^(Z.of_nat 17+1)) with b.
   unfold lam2 in *. lia.
 - apply (proj2 (Z.mul_le_mono_pos_l _ _ (lam2^(Z.of_nat 18+1)) ltac:(vm_compute;reflexivity))).
   rewrite gap_factor by lia.
   refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ (muL lam2^Z.of_nat 18) ltac:(vm_compute;discriminate) A)).
   clear - R C.
   let a:=eval vm_compute in (muL lam2^Z.of_nat 18) in
    change (muL lam2^Z.of_nat 18) with a.
   let b:=eval vm_compute in (lam2^(Z.of_nat 18+1)) in
    change (lam2^(Z.of_nat 18+1)) with b.
   unfold lam2 in *. lia.
Qed.
