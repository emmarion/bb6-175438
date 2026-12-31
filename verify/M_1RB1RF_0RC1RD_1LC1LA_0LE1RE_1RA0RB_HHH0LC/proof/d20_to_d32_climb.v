(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import c3_to_d16_seeds r_to_t_count.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3d28_climb.
Import lin3d14_kappa lin3d18_frame.
Definition cstep (P : nat) (e : Z) (H : nat) : Z := (4 * e + Z.of_nat H - beta P)%Z.
End lin3d28_climb.

Module lin3d20_eA.
Import lin3k_phi lin3d16_seeds lin3d18_frame.
Lemma pk_ge n : 13 <= pk n.
Proof. destruct n; cbn [pk]; [lia|]. pose proof (Lp_pos n). lia. Qed.
End lin3d20_eA.

Module lin3d32_rho.
Import lin3t_round lin3k_phi lin3d14_kappa lin3d18_frame.
Definition c1 (P : nat) : Z := UO P t1 (S P).
Lemma rnd_end w : ~ In pBp w -> snd (rnd w) = true.
Proof.
  apply rndc_end.
Qed.
End lin3d32_rho.

Module lin3d32_climb.
Import lin3k_phi lin3d14_kappa lin3d18_frame lin3d18_late lin3d32_rho.
Lemma c1_formula P : 1 <= P -> c1 P = (2 * Z.of_nat P + Z.of_nat (SW P) + 4)%Z.
Proof. intro HP. unfold c1. rewrite (U_P1 P HP), (U_P P HP). unfold e. lia. Qed.
Theorem beta_c1 P : 1 <= P -> beta P = (c1 (S P) - 4 * c1 P + 4)%Z.
Proof.
  intro HP. unfold beta. rewrite (c1_formula P HP), (c1_formula (S P) ltac:(lia)). lia.
Qed.
Lemma six_Lp j : (Z.of_nat (6 * Lp j) = 2 * 4 ^ Z.of_nat (S j) - 2)%Z.
Proof. pose proof (Lp_Z j). lia. Qed.
End lin3d32_climb.
