From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3d14_kappa lin3d25_comp lin3d25_window lin3d32_rho lin3d32_climb.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition c1N (P : nat) : Z := 2 * Z.of_nat P + Z.of_nat (SWN P) + 4.
Lemma c1N_eq P : (1 <= P)%nat -> c1 P = c1N P.
Proof. intro HP. rewrite c1_formula by exact HP. unfold c1N. rewrite SWN_eq. reflexivity. Qed.
Definition betaN (P : nat) : Z := c1N (S P) - 4 * c1N P + 4.
Lemma betaN_eq P : (1 <= P)%nat -> beta (FO P t1) = betaN P.
Proof. intro HP. rewrite beta_c1 by exact HP. unfold betaN. rewrite !c1N_eq by lia. reflexivity. Qed.
Definition cAN (P : nat) : Z := dN P - betaN P.
Lemma cAN_eq P : (1 <= P)%nat -> cA P = cAN P.
Proof. intro HP. unfold cA, cAN. rewrite dN_eq, betaN_eq by exact HP. reflexivity. Qed.
