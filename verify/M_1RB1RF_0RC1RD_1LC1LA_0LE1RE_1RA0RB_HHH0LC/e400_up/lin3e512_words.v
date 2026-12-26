From L3 Require lin3e27_geo lin3e511_scale lin3e512_hit lin3e93_sweep.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e511_scale lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_hit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Lemma carry_first d : exists z, carryA d=3185+p4 (spanT d)*z.
Proof.
 destruct (weight_shape d (S d)) as [_ [v E]].
 exists (87*(1+4*lam2)*v). unfold carryA,raised. rewrite E. ring.
Qed.
