From L3 Require lin3e223_place lin3e227_upper lin3e259_index lin3e27_geo lin3e309_factors lin3e38_k2 lin3e547_product lin3e547_unit lin3e570_row lin3e573_order lin3h68_root.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e223_place lin3e227_upper lin3e259_index lin3e309_factors lin3e547_product lin3e547_unit lin3e570_row lin3e573_order lin3h68_root.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma squeeze_arith v X Bp i W s cc :
 0<Bp -> 0<=X -> 0<=i -> 0<=W ->
 3*v<=cc*X -> W*X<=16336*s*Bp -> cc*16336*Bp<=i*(3*W) -> v<=i*s.
Proof.
 intros PB PX PI PW T1 S1 T2.
 apply (Z.mul_le_mono_pos_r _ _ (3*16336*Bp) ltac:(lia)).
 assert (A1:3*v*(16336*Bp)<=cc*X*(16336*Bp)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A2:cc*16336*Bp*X<=i*(3*W)*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A3:3*i*(W*X)<=3*i*(16336*s*Bp)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (v*(3*16336*Bp)) with (3*v*(16336*Bp)) by ring.
 eapply Z.le_trans;[exact A1|].
 replace (cc*X*(16336*Bp)) with (cc*16336*Bp*X) by ring.
 eapply Z.le_trans;[exact A2|].
 replace (i*(3*W)*X) with (3*i*(W*X)) by ring.
 eapply Z.le_trans;[exact A3|].
 replace (3*i*(16336*s*Bp)) with (i*s*(3*16336*Bp)) by ring. apply Z.le_refl.
Qed.
Lemma toll_squeeze k i W :
 (7<=k)%nat -> 0<=i -> 0<=W ->
 W*root_power k<=startMass k*base_power k ->
 (32*lam2-29)*16336*base_power k<=i*(3*W) ->
 vL lam2 (kap2K k) (tollL (upperP k))<=i*startMassL true k.
Proof.
 intros K PI PW S1 T2. pose proof (toll_cost k K) as T1.
 destruct (initial_ratio k ltac:(lia)) as (PX & PB & _). cbv zeta in PX,PB.
 rewrite (mass_scale true k ltac:(lia)) in S1. unfold seedFactor in S1.
 exact (squeeze_arith _ _ _ _ _ _ _ PB (Z.lt_le_incl _ _ PX) PI PW T1 S1 T2).
Qed.
Lemma even_form a : (S (S (2*a)) mod 2=0)%nat.
Proof.
 replace (S (S (2*a))) with (0+S a*2)%nat by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Lemma full_first b k C : (C mod 2=0)%nat -> rootFullL b k C -> rootFirstL b k C.
Proof.
 intros E H. left. unfold rootFullL in H. cbv zeta in H. unfold valueAt in H. unfold rowPrice.
 replace (C/2)%nat with (markerAt 2 C);[exact H|].
 unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia.
Qed.
Local Opaque lin3e671_law.rootDate Z.pow.
