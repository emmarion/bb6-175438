From L3 Require Import c0_to_c0_closure c3_to_d28_climb.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3d14_kappa.
Import lin3t_round lin3d14_kappa lin3d25_comp.
From Coq Require Import List Arith Lia ZArith.
Import lin3d25_train.
Import ListNotations.
Local Open Scope nat_scope.
Lemma muZ_S P : (2 ^ muZ (S P) = 4 * 2 ^ muZ P)%Z.
Proof.
  unfold muZ. replace (Z.of_nat (2 * S P + 3)) with (Z.of_nat (2 * P + 3) + 2)%Z by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.
Theorem stepB_y P (y : Z) H : (stepm P (y - Kturn P) H + Kturn P = 4 * y + (Z.of_nat H - 2 ^ muZ (S P)) + cA (S P))%Z.
Proof.
  rewrite stepm_eq, muZ_S. unfold Kturn, cA.
  destruct (cA_eq_cB P t1 (or_intror eq_refl)) as [E _]. lia.
Qed.
