From L3 Require Import lin3k_phi lin3b1_jump lin3d14_kappa.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma Lp_ge4 n : 4 * n + 1 <= Lp n.
Proof. induction n as [|n IH]; cbn [Lp]; lia. Qed.
Lemma blk_tailC n : 1 <= n -> blk n (n + 1) = repeat pD (n - 1) ++ [pC].
Proof.
  induction n as [|n IH]; intro H; [lia|].
  destruct n as [|m].
  - reflexivity.
  - rewrite (blkS_D (S m) (S (S m) + 1)) by (pose proof (Lp_ge4 (S m)); lia).
    replace (S (S m) + 1 - 1) with (S m + 1) by lia. rewrite IH by lia.
    replace (S (S m) - 1) with (S (S m - 1)) by lia. reflexivity.
Qed.
Theorem blk_pk n : 1 <= n ->
  blk (n + 3) (18 * Lp n + n + 10) = [pC; pD; pB] ++ repeat pD (n - 1) ++ [pC].
Proof.
  intro Hn. pose proof (Lp_ge4 n) as H4.
  replace (n + 3) with (S (S (S n))) by lia.
  assert (L1 : Lp (S n) = 4 * Lp n + 1) by reflexivity.
  assert (L2 : Lp (S (S n)) = 16 * Lp n + 5) by (cbn [Lp]; lia).
  rewrite (blkS_C (S (S n))) by (rewrite L2; lia). rewrite L2.
  replace (18 * Lp n + n + 10 - (16 * Lp n + 5) - 1) with (2 * Lp n + n + 4) by lia.
  rewrite (blkS_D (S n)) by (rewrite L1; lia).
  replace (2 * Lp n + n + 4 - 1) with (2 * Lp n + n + 3) by lia.
  rewrite (blkS_B n) by lia.
  replace (2 * Lp n + n + 3 - 2 * Lp n - 2) with (n + 1) by lia.
  rewrite blk_tailC by exact Hn. reflexivity.
Qed.
Lemma dsum_dg_repD k : dsum (dg (repeat pD k)) = k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. rewrite IH. lia. Qed.
Lemma dsum_dg_app w1 w2 : dsum (dg (w1 ++ w2)) = dsum (dg w1) + dsum (dg w2).
Proof. induction w1 as [|x w IH]; [reflexivity|]. cbn [app dg]. rewrite !dsum_app, IH. lia. Qed.
Lemma Lp3 n : Lp (n + 3) = 64 * Lp n + 21.
Proof. replace (n + 3) with (S (S (S n))) by lia. cbn [Lp]. lia. Qed.
Theorem SW_pk n : 1 <= n -> SW (46 * Lp n + 13) = 46 * Lp n + 12.
Proof.
  intro Hn. pose proof (Lp_ge4 n) as H4.
  set (j := 46 * Lp n + 10 - n).
  replace (46 * Lp n + 13) with (j + (n + 3)) by (unfold j; lia).
  rewrite (SW_arun j (n + 3)) by (rewrite Lp3; unfold j; lia).
  rewrite Lp3. replace (64 * Lp n + 21 - (1 + j)) with (18 * Lp n + n + 10) by (unfold j; lia).
  rewrite blk_pk by exact Hn. rewrite !dsum_dg_app, dsum_dg_repD. cbn [dg pdig app dsum]. unfold j. lia.
Qed.
Theorem e_pk n : 1 <= n -> e (46 * Lp n + 13) = (-1)%Z.
Proof. intro Hn. unfold e. rewrite SW_pk by exact Hn. lia. Qed.
Theorem e_p1 : e 13 = 1%Z.
Proof.
  unfold e. replace 13 with (11 + 2) by reflexivity. rewrite (SW_arun 11 2) by (cbn; lia).
  vm_compute. reflexivity.
Qed.
Theorem e_p2 : e 59 = (-1)%Z.
Proof.
  unfold e. replace 59 with (56 + 3) by reflexivity. rewrite (SW_arun 56 3) by (cbn; lia).
  vm_compute. reflexivity.
Qed.
Theorem e_pk_all n : e (46 * Lp n + 13) = (-1)%Z.
Proof. destruct n as [|n]; [exact e_p2 | apply e_pk; lia]. Qed.
