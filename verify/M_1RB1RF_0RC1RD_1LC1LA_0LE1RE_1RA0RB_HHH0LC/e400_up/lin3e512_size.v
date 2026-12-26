From L3 Require lin3e27_geo lin3e508_dist lin3e511_scale lin3e512_hit lin3e93_sweep.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e508_dist lin3e511_scale lin3e93_sweep.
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
Lemma carry_room d :
 3185<=carryA d /\ 32*carryA d<=p4 (height d) /\
 16000<=carryB d /\ 32*carryB d<=p4 (height d).
Proof.
 destruct (weight_bound d (S d) ltac:(lia)).
 unfold height,carryA,carryB,raised,lam2. rewrite quad_plus. change (p4 24) with 281474976710656. lia.
Qed.
