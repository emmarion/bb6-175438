From L3 Require Import e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e8_arith.
Import lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3r13_psi lin3e8_arith lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope N_scope.
Definition kap (P : nat) : N := cellsW (blkN P (LpN P - 3)).
Lemma cellsO P s : cellsFN (FO P t1) s = (rl (enc (phiO P (N.to_nat s))) + 1)%nat.
Proof. unfold cellsFN. destruct (phiFN_O P s) as [-> ->]. reflexivity. Qed.
Lemma cQ_cells P : (1 <= P)%nat ->
  (cellsFN (FO P t1) (scN P + 1) + cQ (S P) = cellsFN (FO P t1) (scN P) + 3)%nat.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5. pose proof (LpN_eq P) as EL.
  unfold cQ. replace (S P - 1)%nat with P by lia.
  rewrite (lin3e1b_fastphi2.phiONW2_last P).
  destruct (conjO P (2 * Lp P - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc]. rewrite Hc.
  apply roundT_cells in Hc. rewrite !cellsO.
  replace (N.to_nat (scN P + 1)) with (2 * Lp P - 1)%nat by (unfold scN; lia).
  replace (N.to_nat (scN P)) with (2 * Lp P - 1 - 1)%nat by (unfold scN; lia).
  cbn [tlen tc length] in Hc. lia.
Qed.
Lemma cells_sc P : (1 <= P)%nat -> N.of_nat (cellsFN (FO P t1) (scN P)) = 12 + 6 * N.of_nat P + kap P.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO P t1) (scN P) (or_intror eq_refl)) by (unfold scN; cbn [maxSN]; lia).
  unfold hdF, rrF, gB, kap, scN. cbn [isOdd levF baseF tlen tc length].
  destruct (N.eqb_spec (2 * LpN P - 2) 0); [lia|]. destruct (N.leb_spec (2 * LpN P - 2) (LpN P)); [lia|].
  replace (2 * LpN P - 2 - LpN P - 1) with (LpN P - 3) by lia. lia.
Qed.
Lemma cells_sc1 P : (1 <= P)%nat ->
  N.of_nat (cellsFN (FO P t1) (scN P + 1)) = 12 + 6 * N.of_nat P + cellsW (blkN P (LpN P - 2)).
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO P t1) (scN P + 1) (or_intror eq_refl)) by (unfold scN; cbn [maxSN]; lia).
  unfold hdF, rrF, gB, scN. cbn [isOdd levF baseF tlen tc length].
  destruct (N.eqb_spec (2 * LpN P - 2 + 1) 0); [lia|]. destruct (N.leb_spec (2 * LpN P - 2 + 1) (LpN P)); [lia|].
  replace (2 * LpN P - 2 + 1 - LpN P - 1) with (LpN P - 2) by lia. lia.
Qed.
Lemma cells_0 P : (1 <= P)%nat ->
  N.of_nat (cellsFN (FO (S P) t1) 0) = 21 + 6 * N.of_nat P + cellsW (blkN P (LpN P - 2)).
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO (S P) t1) 0 (or_intror eq_refl)) by (cbn [maxSN]; lia).
  unfold hdF, rrF, gB. cbn [isOdd levF baseF tlen tc length N.eqb].
  rewrite LpN_S. cbn [blkN].
  destruct (N.eqb_spec (4 * LpN P + 1 - 1) 0); [lia|]. destruct (N.leb_spec (4 * LpN P + 1 - 1) (LpN P)); [lia|].
  destruct (N.leb_spec (4 * LpN P + 1 - 1) (2 * LpN P)); [lia|].
  destruct (N.eqb_spec (4 * LpN P + 1 - 1) (2 * LpN P + 1)); [lia|].
  destruct (N.leb_spec (4 * LpN P + 1 - 1) (3 * LpN P + 1)); [lia|].
  replace (4 * LpN P + 1 - 1 - 3 * LpN P - 2) with (LpN P - 2) by lia. cbn [cellsW ccl]. lia.
Qed.
Lemma Kc1 P : Kc (FO P t1) 1 = (- 10 - 4 * Z.of_nat P)%Z.
Proof. unfold Kc, offR. cbn [isOdd levF baseF tlen tc length N.eqb Pos.eqb]. lia. Qed.
Lemma AP_closed P : (1 <= P)%nat ->
  AP P = (6 * Z.of_N (LpN P) - 8 - 2 * Z.of_nat P - Z.of_N (kap P))%Z.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5. pose proof (cells_sc P HP) as E.
  unfold AP, psiC, psi. rewrite Kc1. apply (f_equal Z.of_N) in E. rewrite nat_N_Z in E.
  rewrite E. unfold scN. lia.
Qed.
Theorem KU_closed P : (1 <= P)%nat ->
  KU P = (24 * Z.of_N (LpN P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kap P))%Z.
Proof. intro HP. pose proof (LpN_ge5 P HP) as H5. unfold KU. rewrite (AP_closed P HP). unfold scN. lia. Qed.
Theorem KR_KU P : (1 <= P)%nat -> KR P = KU P.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  pose proof (cQ_cells P HP) as E1. pose proof (cells_sc1 P HP) as E2. pose proof (cells_0 P HP) as E3.
  pose proof (cells_sc P HP) as E4.
  unfold KR, KU. rewrite (Kc1 (S P)), (AP_closed P HP). unfold psi, scN. lia.
Qed.
Definition mZ (h : nat) : Z := (4 ^ Z.of_nat (S h))%Z.
Lemma mZ_pos h : (0 < mZ h)%Z.
Proof. unfold mZ. apply Z.pow_pos_nonneg; lia. Qed.
Lemma mZ_4 h : (mZ h = 4 * 4 ^ Z.of_nat h)%Z.
Proof. unfold mZ. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma mod_mZ_4 h a : ((a mod mZ h) mod 4 = a mod 4)%Z.
Proof.
  symmetry. apply Zmod_div_mod; [lia|apply mZ_pos|]. exists (4 ^ Z.of_nat h)%Z. rewrite mZ_4. lia.
Qed.
Fixpoint trailR (Gs : list N) (rr : side) : side :=
  match Gs with
  | [] => rr
  | G2 :: Gs' => [S1]^^6 *> [S0]^^(N.to_nat G2) *> trailR Gs' rr
  end.
Definition btoks (Bs : list N) : list nat := flat_map (fun X => [2%nat; N.to_nat X]) Bs.
Definition gz (G2 : N) : Z := (Z.of_N G2 - 4)%Z.
Lemma btoks_app A B : btoks (A ++ B) = btoks A ++ btoks B.
Proof. unfold btoks. apply flat_map_app. Qed.
Lemma trR_ne K r Gs : trR K r Gs <> [].
Proof. destruct Gs; discriminate. Qed.
