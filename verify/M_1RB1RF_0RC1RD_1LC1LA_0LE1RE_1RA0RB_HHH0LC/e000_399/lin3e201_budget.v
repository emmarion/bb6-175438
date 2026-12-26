From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e126_frz2 lin3e126_foldz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cube t : 20<=t ->
 1000000*((t+1)*(t+1)*(t+1)) <= 4*(1000000*(t*t*t)).
Proof.
 intro H. assert (A:20*t<=t*t) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:20*(t*t)<=t*t*t) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 replace ((t+1)*(t+1)*(t+1)) with (t*t*t+3*(t*t)+3*t+1) by ring. lia.
Qed.
Lemma pow_lower t : (20<=t)%nat ->
 1000000*(Z.of_nat t*Z.of_nat t*Z.of_nat t)<=4^Z.of_nat t.
Proof.
 induction 1;[vm_compute;discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. apply Z.le_trans with
 (4*(1000000*(Z.of_nat m*Z.of_nat m*Z.of_nat m)));[apply cube|];lia.
Qed.
Definition debit q := (4*(mk2 (2*q+1) q+1)+32*q+46)%nat.
Lemma cost_upper t : (20<=t)%nat -> Z.of_nat (debit (4*t+7)) <= 4^Z.of_nat t.
Proof.
 intro H. apply Z.le_trans with (1000000*(Z.of_nat t*Z.of_nat t*Z.of_nat t));[|now apply pow_lower].
 unfold debit. repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul.
 rewrite <- mk2_Z. repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul.
 set (z:=Z.of_nat t).
 assert (A:20*z<=z*z) by (apply Z.mul_le_mono_nonneg_r;unfold z;lia).
 assert (B:20*(z*z)<=z*z*z) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;unfold z in *;lia).
 unfold mk2Z. change (Z.of_nat 4) with 4. change (Z.of_nat 1) with 1.
 change (Z.of_nat 2) with 2. change (Z.of_nat 7) with 7.
 change (Z.of_nat 32) with 32. change (Z.of_nat 46) with 46.
 ring_simplify. unfold z in *. lia.
Qed.
