From L3 Require lin3e15_inst lin3e40_lvg lin3e503_direct lin3e522_exact lin3e522_land lin3e522_pattern lin3e9_inv lin3e9_unit lin3k_phi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e9_unit lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_direct.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e15_inst.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e40_lvg lin3e522_pattern lin3e522_exact lin3e522_land lin3e503_direct.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma upper_tests P h c l k lo M D r :
 (4<=P)%nat -> LvG (ucz3 lin3k_phi.pA) P h c l k lo M false h D ->
 lo<=r<=M -> r mod mZ h=c ->
 upper_land P (Z.to_N r) /\ merge_test P D r.
Proof.
 intros H (_ & _ & Cl & L & Land & _ & E & W & B & D0 & U & _ & _ & _ & G) X R.
 pose proof (Land _ R X) as A.
 split;[exact (proj1 (upper_land_iff _ _ H) A)|].
 exact (any_pattern P H (KR P) D eq_refl E B _ h h c r Cl ltac:(lia) A G ltac:(lia) R W).
Qed.
