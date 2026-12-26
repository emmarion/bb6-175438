From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e697_power lin3e697_block lin3e92_crossz lin3e83_law.
Local Open Scope Z_scope.
Lemma scale_seven : pK 7=125607.
Proof. rewrite pK_l. vm_compute. reflexivity. Qed.
Lemma paired_upper : paired^1695<=2^125402.
Proof.
 refine (block_up paired 60 15 28 4439 1110 _ _ _ _ _ _ _ _);
   vm_compute;discriminate.
Qed.
Lemma paired_lower : 2^125438<=paired^1695*muL lam2.
Proof.
 refine (block_down paired 58 13 29 4291 999 (muL lam2) _ _ _ _ _ _ _ _);
   vm_compute;discriminate.
Qed.
