(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c3_to_d16_seeds d18_to_d26_hand r_to_t_count.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3d27_levels.
Import lin3t_round lin3k_phi lin3b1_jump lin3d16_seeds lin3d18_frame lin3d26_hand.
Lemma wk_room n : 1 <= n -> wk (n - 1) + 2 <= Lp (pk n).
Proof.
  intro H. destruct n as [|n]; [lia|]. replace (S n - 1) with n by lia.
  unfold pk, wk. pose proof (Lp_ge4 (46 * Lp n + 12)) as L.
  replace (46 * Lp n + 13) with (S (46 * Lp n + 12)) by lia. pose proof (Lp_pos n). lia.
Qed.
Lemma UO_calc P s : s <= 2 * Lp P ->
  UO P t1 s = (3 * Z.of_nat s + Z.of_nat (dsum (phiON P 0)) - Z.of_nat (dsum (phiON P (N.of_nat s))))%Z.
Proof.
  intro Hs. rewrite (UO_formula P t1) by exact Hs. rewrite phiON_eq.
  change 0%N with (N.of_nat 0). rewrite phiON_eq. reflexivity.
Qed.
End lin3d27_levels.

Module lin3e65_const.
Import lin3k_phi lin3d16_comp lin3d16_seeds lin3d18_comp lin3d18_lock lin3d25_comp lin3d26_hand lin3d27_levels.
Local Open Scope Z_scope.
Definition aL (m : nat) : Z := Z.of_nat (Lp m).
Definition gBk (m : nat) : Z := 834 + 1382 * aL m.
Definition zAk (m : nat) : Z := -266 - 538 * aL m.
Lemma aL_S m : aL (S m) = 4 * aL m + 1.
Proof. unfold aL. cbn [Lp]. lia. Qed.
Lemma Vreg_lin P n s : (s <= 2 * Lp P)%nat -> Vreg P n s = Z.of_nat n + 3 * Z.of_nat s + 7 - Sc P.
Proof.
  intro Hs. rewrite <- (Vreg_jump P n s 0 ltac:(lia) Hs). unfold Vreg, Sc.
  rewrite (UO_calc P 0 ltac:(lia)). change (N.of_nat 0) with 0%N. lia.
Qed.
Theorem gSB_locked m : 2 ^ muZ (pk (S m)) + 1200 * aL m + 676 = 2 ^ muZ (pk (S m)) - cA (pk (S m)) - 3 * zAk m.
Proof. rewrite cA_closed. unfold zAk, aL. lia. Qed.
End lin3e65_const.
