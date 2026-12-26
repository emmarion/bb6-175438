From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e9_inv lin3e16_child lin3e16_turn lin3e19_cert lin3e21_res lin3e35_kap lin3e35_cst.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition dK (ka : nat) : N := (30 * 2 ^ N.of_nat (PbK ka) + 505 * 4 ^ N.of_nat ka - 16)%N.
Definition crK (ka : nat) : Z := (1020 * 2 ^ Z.of_nat (PbK ka) + 17170 * 4 ^ Z.of_nat ka - 1819)%Z.
Local Open Scope Z_scope.
Lemma dK_Z ka : Z.of_N (dK ka) = 30 * 2 ^ Z.of_nat (PbK ka) + 505 * 4 ^ Z.of_nat ka - 16.
Proof.
  unfold dK. pose proof (N.pow_nonzero 4 (N.of_nat ka) ltac:(lia)) as H4.
  rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z. reflexivity.
Qed.
Lemma pow4_L n : 4 ^ Z.of_nat (S n) = 3 * Z.of_N (LpN n) + 1.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite LpN_S.
  replace (Z.of_nat (S (S n))) with (Z.succ (Z.of_nat (S n))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma lK_Z ka : (1 <= ka)%nat -> 4 ^ Z.of_nat ka = 3 * Z.of_N (lK ka) + 1.
Proof. intro H. unfold lK. replace ka with (S (ka - 1)) at 1 by lia. apply pow4_L. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P0 := P0K ka.
Lemma P0_Z : Z.of_nat P0 = 23 * Z.of_N (lK ka) + 4.
Proof. unfold P0, P0K. lia. Qed.
Theorem V0_K : V0 P0 = 6 * Z.of_nat P0 + 14.
Proof. unfold V0. rewrite pow4_L. unfold P0. rewrite (Cz_K ka Hk). lia. Qed.
Theorem c1Z_K kc : c1Z P0 (dK ka) kc =
  20 * 2 ^ Z.of_nat (PbK ka) + 1010 * Z.of_N (lK ka) + 326 - 5 * (2 * Z.of_nat P0 + 2 + kc).
Proof.
  unfold c1Z. rewrite V0_K, dK_Z, (lK_Z ka ltac:(lia)).
  match goal with |- ?a / 3 = ?b => replace a with (b * 3) by lia end. apply Z.div_mul. lia.
Qed.
Theorem hcr_K kc : debc P0 = 4%nat ->
  30 * crK ka = 22185 * (30 * FF P0 - 1) * (17 * c1Z P0 (dK ka) kc)
                - 255 * R30 P0 (c1Z P0 (dK ka) kc) (kpZ P0 kc) kc (debc P0) 0.
Proof.
  intro Hd. rewrite Hd, c1Z_K. unfold R30, KK, L30, PO30, CD15, kpZ. cbv zeta.
  pose proof (psiO_K ka Hk) as EO. pose proof (cQ_K ka Hk) as EQ. unfold PK in EO, EQ. fold P0 in EO, EQ.
  rewrite EO, EQ. unfold P0. rewrite (psiE_K ka Hk), (cOv_K ka Hk), (U16_K ka Hk), uE_zero. fold P0.
  assert (HF : FF P0 = 4 * (3 * Z.of_N (LpN P0) + 1)).
  { unfold FF. replace (Z.of_nat (P0 + 2)) with (Z.succ (Z.of_nat (S P0))) by lia. rewrite Z.pow_succ_r by lia. rewrite pow4_L. reflexivity. }
  rewrite HF. unfold crK. rewrite (lK_Z ka ltac:(lia)).
  replace (Z.of_nat (S (2 * P0 + 2))) with (2 * Z.of_nat P0 + 3) by lia.
  replace (Z.of_nat (S P0)) with (Z.of_nat P0 + 1) by lia.
  rewrite P0_Z. change (Z.of_nat 0) with 0. change (Z.of_nat 4) with 4.
  generalize (2 ^ Z.of_nat (PbK ka)), (Z.of_N (LpN P0)), (Z.of_N (lK ka)). intros W L0 l. ring.
Qed.
Theorem hcr0_K : 0 <= crK ka.
Proof.
  unfold crK. pose proof (Z.pow_nonneg 2 (Z.of_nat (PbK ka)) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)). lia.
Qed.
End Kappa.
