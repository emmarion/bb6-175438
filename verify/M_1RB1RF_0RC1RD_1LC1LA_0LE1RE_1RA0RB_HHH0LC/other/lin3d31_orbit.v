From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia ZArith NArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma phiE_N P (x : N) : phiE P (N.to_nat x) = phiEN P x.
Proof.
  change (phiE P (N.to_nat x)) with (fst (phiF (FE P tE) (N.to_nat x))).
  rewrite <- phiFN_eq, N2Nat.id. reflexivity.
Qed.
Lemma phiO_N P (x : N) : phiO P (N.to_nat x) = phiON P x.
Proof.
  change (phiO P (N.to_nat x)) with (fst (phiF (FO P tE) (N.to_nat x))).
  rewrite <- phiFN_eq, N2Nat.id. reflexivity.
Qed.
