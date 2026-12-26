From L3 Require lin3e223_place lin3e227_upper lin3e257_measured lin3e27_geo lin3e305_room lin3e309_factors lin3e38_fin lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e41_inv lin3e41_tow lin3e504_hist lin3e550_scale lin3e555_order lin3e573_order lin3e669_origin lin3e697_mass lin3e702_case lin3e712_view lin3e713_band lin3e93_sweep.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e305_room lin3e309_factors lin3e504_hist lin3e550_scale lin3e555_order lin3e573_order lin3e669_origin lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e547_product.increase lin3e547_product.startMass lin3e547_product.limitMass base_power root_power lin3e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
From L3 Require Import lin3e41_inv lin3e697_mass lin3e702_case lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque valueAt.
From L3 Require Import lin3e713_band lin3e712_view lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent root_power.
Lemma zero_capital d r u :
 LvD d -> capital d (valueAt d r u 0)=dlam d^Z.of_nat u*capital d r.
Proof.
 intro D. rewrite mass_mark by (assumption||lia). unfold gainAt. rewrite Nat.sub_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma direct_mass k h c a b t e n j x y z r u :
 let d:=d2T k h c a b t e n j x y z in
 LvD d ->
 vL lam2 a (valueAt d r u 0)=lam2^Z.of_nat u*vL lam2 a r.
Proof.
 intros d V. exact (zero_capital d r u V).
Qed.
Lemma zero_band k q :
 (7<=k)%nat -> lowerBand k q ->
 let x:=valueAt (lowD k 3) (due k 0%nat) (S q) 0 in
 13*lam2*root_power k<=vL lam2 (kap2K k) x<=66*lam2*root_power k.
Proof.
 intros K H x.
 pose proof (money_band k q K H) as D.
 rewrite initial_eq in D.
 pose proof (direct_mass k (k+5) (c2K k) (kap2K k) (lo2K k) (M2K k) false
   (k+5) (D02K k) (k+5) (k+6) 3 (due k 0%nat) (S q)
   (proj1 (proj1 (bottom_ready k K)))) as A.
 rewrite <-A in D. exact D.
Qed.
Theorem end_price k q :
 (7<=k)%nat -> lowerBand k q ->
 p4 (upperP k)<=Z.of_N (paidGap k q)<=64*p4 (upperP k).
Proof.
 intros K H. pose proof (zero_band k q K H) as D.
 pose proof (root_constant k ltac:(lia)) as B.
 change (kap2K k<=lam2*root_power k) in B.
 pose proof (kap_all k 0 ltac:(lia)) as C. change (0<=kap2K k) in C.
 pose proof (regPL k 1 ltac:(lia)) as R. change (RegSz (upperP k)) in R.
 pose proof (L_A _ R) as A. pose proof (n_A _ R) as N. pose proof (lin3e38_sz.A_big _ R) as L.
 unfold paidGap,tollL. rewrite UK_R by exact R. rewrite p4_eq.
 unfold vL,root_power,lam2 in *. cbv zeta in D |- *. lia.
Qed.
