From L3 Require lin3m2_ahalf.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e16_child lin3e21_chk lin3r13_psi lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e83_law lin3e35_cst.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e95_end.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section C.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0 := (P0K ka).
Notation rho := (rk P0 (dK ka) (G0K ka) nn).
Lemma cells_last : Z.of_nat (cellsF (FE (S P0) tE) rho) = kcK ka.
Proof.
  pose proof Hfit as [H1 _].
  destruct (lin3e21_chk.resB_e19 P0 (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (resB_ok ka nn Hk Hfit) (nn - 1) (le_n _))
    as (_ & Ch & _).
  replace (S (nn - 1)) with nn in Ch by lia. destruct Ch as (_ & _ & _ & Ec).
  rewrite <- Ec. unfold lin3e16_child.cE. rewrite <- cellsFN_eq. unfold cellsFN. cbn [phiFN fst snd tlen tc length].
  rewrite Nat.add_0_r. reflexivity.
Qed.
Lemma cells_zero : Z.of_nat (cellsF (FE (S P0) tE) 0) = 7 * Z.of_nat P0 + 19.
Proof.
  pose proof (psiE_K ka Hk) as E. unfold lin3r13_psi.psi in E. change 0%N with (N.of_nat 0) in E. rewrite cellsFN_eq in E. lia.
Qed.
Lemma kc_le : kcK ka <= 7 * Z.of_nat P0 + 15.
Proof. unfold kcK. destruct (Nat.odd ka); lia. Qed.
Theorem used_last :
  Z.of_nat (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0)) = 3 * Z.of_nat rho + 7 * Z.of_nat P0 + 19 - kcK ka.
Proof.
  rewrite (cOv_K ka Hk), Nat.add_0_r. unfold usedF. rewrite Nat.sub_diag.
  pose proof cells_last. pose proof cells_zero. pose proof kc_le. lia.
Qed.
Theorem used_last_GK :
  Z.of_nat (4 + (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0))) = 2 * Z.of_N (GK ka (i0K ka + nn)) + 9 * Z.of_nat P0 + 25.
Proof.
  pose proof used_last as U. destruct (last_chunk_nums ka nn Hk Hfit) as [E _]. cbv zeta in E. lia.
Qed.
End C.
Definition gOf (ka nn : nat) : Z := tok1 ka (i0K ka + (nn - 2)) - 2 * Z.of_N (GK ka (i0K ka + nn)) - 9 * Z.of_nat (P0K ka) - 27.
Definition hOf (ka nn : nat) : Z := tokJ ka (i0K ka + (nn - 2)) 2 - 2.
Lemma room_gOf ka nn : (3 <= ka)%nat -> fitsK ka nn -> 0 <= gOf ka nn ->
  tok1 ka (i0K ka + (nn - 2)) - 2 =
  Z.of_nat (4 + (usedF (FE (S (P0K ka)) tE) (rk (P0K ka) (dK ka) (G0K ka) nn) (rk (P0K ka) (dK ka) (G0K ka) nn) + lin3m2_ahalf.cOv (S (P0K ka)) + Z.to_nat (gOf ka nn))).
Proof.
  intros Hk Hfit Hg. pose proof (used_last_GK ka nn Hk Hfit) as U. unfold gOf in *. lia.
Qed.
