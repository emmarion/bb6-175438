From L3 Require lin3e309_factors lin3e310_early.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e309_factors.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque base_power root_power lin3e83_law.pK.
Local Open Scope Z_scope.
Local Transparent base_power.
Lemma base_big k : (7<=k)%nat -> 2^9<=base_power k.
Proof.
 intro K. unfold base_power. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3e310_early.early_base k ltac:(lia)). lia.
Qed.
Local Open Scope nat_scope.
