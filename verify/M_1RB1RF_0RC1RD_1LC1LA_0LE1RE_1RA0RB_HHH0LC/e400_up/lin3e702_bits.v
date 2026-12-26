From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e699_bits.
Local Open Scope Z_scope.
Lemma low_ceiling : lam2^3486*(8*Yq 7 20 5)<=2^125579.
Proof.
 refine (upper_extra lam2 355 291 9 12777 10586 (8*Yq 7 20 5) _ _ _ _ _ _ _ _ _);
  vm_compute;discriminate.
Qed.
