From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3d16_comp lin3d16_seeds lin3d18_comp lin3d18_lock lin3d25_comp lin3d26_hand lin3d27_levels.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
