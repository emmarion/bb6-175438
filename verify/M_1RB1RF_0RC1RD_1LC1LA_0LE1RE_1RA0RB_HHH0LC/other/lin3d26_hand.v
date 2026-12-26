From L3 Require lin3d18_late.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3d14_kappa lin3d16_seeds lin3d25_comp.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope Z_scope.
Definition wk (n : nat) : nat := 50 + 80 * Lp n.
Lemma six_Lp P : 6 * Z.of_nat (Lp P) = 2 ^ muZ P - 2.
Proof.
  pose proof (Lp_Z P) as L. rewrite pow4_pow2 in L. unfold muZ.
  replace (Z.of_nat (2 * P + 3)) with (2 * Z.of_nat (S P) + 1) by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma Lp_ge4 p : (4 * p + 1 <= Lp (S p))%nat.
Proof. pose proof (lin3d18_late.Lp_ge p). cbn [Lp]. lia. Qed.
Lemma cA_closed n : cA (pk (S n)) = 414 * Z.of_nat (Lp n) + 122.
Proof.
  pose proof (e_pkn (S n)) as E. cbn [Nat.eqb] in E.
  destruct (pk (S n)) as [|p] eqn:Ep; [unfold pk in Ep; lia|].
  destruct (cA_eq_cB p t1 (or_intror eq_refl)) as [_ E2]. unfold cA. rewrite E in E2.
  unfold pk in Ep. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in E2. lia.
Qed.
