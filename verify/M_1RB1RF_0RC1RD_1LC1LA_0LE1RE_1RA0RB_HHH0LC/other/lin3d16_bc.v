From L3 Require Import lin3t_round lin3b1_jump lin3d14_kappa.
From Coq Require Import List Arith Lia ZArith.
Local Open Scope Z_scope.
Lemma cells_FE0 p : cellsF (FE (S p) tE) 0 = (6 * p + 16 + SW p)%nat.
Proof. rewrite cellsF_dsum. cbn [phiF fst snd]. rewrite len_phiE, dsum_phiE0. cbn [tlen tc length]. lia. Qed.
