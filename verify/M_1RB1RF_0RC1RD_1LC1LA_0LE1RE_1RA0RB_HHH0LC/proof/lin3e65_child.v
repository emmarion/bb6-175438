From L3 Require Import c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d31_to_e16_pi d40_to_r20_jumpc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3d14_kappa lin3e16_child.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_late lin3d18_lock lin3m3_child lin3e16_child lin3r13_psi.
From Coq Require Import List NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cO_dsum P s : cO P (N.of_nat s) = Z.of_nat (dsum (phiO P s)) + 3 * Z.of_nat (2 * P + 3).
Proof. unfold cO. rewrite lin3d23_casc.phiON_eq, rl_enc, len_phiO. lia. Qed.
Lemma UO_psi P s : (s <= 2 * Lp P)%nat -> UO P t1 s = psi (FO P tE) (N.of_nat s) + cO P 0.
Proof.
  intro Hs. rewrite (UO_formula P s Hs), psiO_cells, (cO_dsum P s).
  change 0%N with (N.of_nat 0). rewrite (cO_dsum P 0). lia.
Qed.
Lemma Vreg_cO P n s : (s <= 2 * Lp P)%nat -> Vreg P n s = Z.of_nat n + 3 * Z.of_nat s + 5 + cO P 0.
Proof.
  intro Hs. rewrite <- (Vreg_jump P n s 0 ltac:(lia) Hs). unfold Vreg.
  rewrite (UO_formula P 0 ltac:(lia)), cellsF_FO_dsum.
  change 0%N with (N.of_nat 0). rewrite (cO_dsum P 0). lia.
Qed.
Lemma Vreg_UO P n s : (s <= 2 * Lp P)%nat -> Vreg P n s - UO P t1 s = Z.of_nat n + cO P (N.of_nat s) + 5.
Proof. intro Hs. rewrite (Vreg_cO P n s Hs), (UO_psi P s Hs), psiO_cells. lia. Qed.
Definition UcR (P : nat) (Y : Z) (uf : Z) : Z :=
  22 * FF P ^ 2 - 120 * (Z.of_nat P + 3) * (FF P + 1) - 127 - 30 * FF P * Y - 15 * (uf - 4).
Theorem child_UV P rho gbc ct P' s' uf inc c (n : nat) : childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (s' <= 2 * LpN P')%N ->
  P' = (2 * P + 3)%nat /\
  15 * (UO P' t1 (N.to_nat s') - cO P' 0) = UcR P (psi (FE (S P) tE) rho - Z.of_N gbc) (Z.of_nat uf) /\
  3 * (Vreg P' (N.to_nat inc + n) (N.to_nat s') - UO P' t1 (N.to_nat s') - Z.of_nat n - 5) =
    3 * cE (S P) rho + 3 * Z.of_N gbc + 2 * FF P + 12 * Z.of_nat P + 43 + 3 * Z.of_nat uf.
Proof.
  intros Hc Hs.
  destruct (child_value P rho gbc ct P' s' uf inc c Hc Hs) as (E1 & E2 & E3).
  assert (Hs' : (N.to_nat s' <= 2 * Lp P')%nat) by (rewrite LpN_eq in Hs; lia).
  split; [exact E1|]. split.
  - rewrite (UO_psi P' _ Hs'), N2Nat.id. unfold UcR. lia.
  - rewrite (Vreg_UO P' _ _ Hs'), N2Nat.id. lia.
Qed.
Local Open Scope N_scope.
