From L3 Require lin3e481_width lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e481_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Lemma mod_price x y h :
 0<=x -> x mod mZ h=Z.of_N y mod mZ h ->
 (y<4^N.of_nat (S h))%N ->
 (Z.to_N x mod 4^N.of_nat (S h)=y)%N.
Proof.
 intros X E B. apply N2Z.inj. rewrite N2Z.inj_mod,Z2N.id by exact X.
 rewrite <- (N.mod_small _ _ B) at 1.
 rewrite N2Z.inj_mod,radix_Z,p4_eq. exact E.
Qed.
