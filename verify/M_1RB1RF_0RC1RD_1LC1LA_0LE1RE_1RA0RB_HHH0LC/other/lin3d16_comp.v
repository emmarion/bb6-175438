From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3t_round lin3d14_kappa.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope Z_scope.
Lemma cells_FO0 P T : cellsF (FO P T) 0 = (6 * P + 9 + 4 + SW P + tlen T)%nat.
Proof. rewrite cellsF_dsum. cbn [phiF fst snd]. rewrite len_phiO, dsum_phiO0. lia. Qed.
Lemma tlen_t1 : tlen t1 = 1%nat. Proof. reflexivity. Qed.
Definition Sc (P : nat) : Z := 3 - Z.of_nat (cellsF (FO P t1) 0).
Definition Fc (P : nat) : Z := 9 + beta (FO P t1) - Z.of_nat (cellsF (FO (S P) t1) 0).
Theorem S_closed P : 2 * Sc P = - (7 * Z.of_nat (2 * P + 3) + 1) - 2 * e P.
Proof. unfold Sc, e. rewrite cells_FO0, tlen_t1. lia. Qed.
Theorem F_closed P : Fc P = - 8 * Z.of_nat (2 * P + 3) + 7 - 4 * e P.
Proof.
  unfold Fc, e. rewrite (beta_FO P t1 ltac:(right; reflexivity)). rewrite cells_FO0, tlen_t1.
  rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Nat2Z.inj_succ. lia.
Qed.
Definition Tthr (P : nat) : Z := 3 * Z.of_nat P + 2 + e P.
