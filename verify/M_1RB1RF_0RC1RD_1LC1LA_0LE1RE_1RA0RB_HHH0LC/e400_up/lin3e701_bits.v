From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e697_block.
Local Open Scope Z_scope.
Lemma tighter_floor : 2^125579<=lam2^3486*(9*Yq 7 20 5).
Proof.
 refine (block_down lam2 118 64 29 4247 2416 (9*Yq 7 20 5) _ _ _ _ _ _ _ _);
  vm_compute;discriminate.
Qed.
