From L3 Require Import e0_to_e0_fastphi.
Import lin3b1_jump lin3e0_fastphi.
From Coq Require Import Lia ZArith.

Local Open Scope N_scope.
Local Open Scope Z_scope.
Lemma LpN_Z p : 6 * Z.of_N (LpN p) + 2 = 2 * 4 ^ Z.of_nat (S p).
Proof.
  pose proof (LpN_q p) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow in H.
  change (Z.of_N 4) with 4%Z in H. lia.
Qed.
Local Close Scope Z_scope.
