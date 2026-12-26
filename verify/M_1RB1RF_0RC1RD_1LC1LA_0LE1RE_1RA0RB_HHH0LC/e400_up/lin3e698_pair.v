From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e550_gain lin3e555_order lin3e697_block.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition multiplier3 := muL lam3*lam3.
Local Opaque lam3 multiplier3.
Lemma gain_pair l n :
 gainAt l (2*n) n=(muL l*l)^Z.of_nat n /\
 gainAt l (S (2*n)) n=(muL l*l)^Z.of_nat n*l.
Proof.
 unfold gainAt. replace (2*n-n)%nat with n by lia.
 replace (S (2*n)-n)%nat with (S n) by lia.
 rewrite Z.pow_mul_l,Nat2Z.inj_succ,Z.pow_succ_r by lia. split;ring.
Qed.
Lemma last_low : gainAt lam3 839 (839/2)<=2^124983.
Proof.
 change (gainAt lam3 (S (2*419)) 419<=2^(124835+148)).
 rewrite (proj2 (gain_pair lam3 419)), Z.pow_add_r by lia.
 apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;vm_compute;discriminate| |pose proof high_scale;lia|exact (proj2 high_scale)].
 refine (block_up multiplier3 15 14 27 4469 4172 _ _ _ _ _ _ _ _);vm_compute;discriminate.
Qed.
Lemma first_high : 2^125130<=gainAt lam3 840 (840/2).
Proof.
 change (2^125130<=gainAt lam3 (2*420) 420). rewrite (proj1 (gain_pair lam3 420)).
 rewrite <- (Z.mul_1_r ( (muL lam3*lam3)^Z.of_nat 420)).
 refine (block_down multiplier3 14 0 30 4171 0 1 _ _ _ _ _ _ _ _);vm_compute;discriminate.
Qed.
