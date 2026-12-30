(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e24_end.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e24_law.
Import lin3k_phi lin3b1_jump lin3d25_train lin3d27_death lin3d44_partial lin3e24_end.
Local Open Scope Z_scope.
Lemma Kd_S K : (1 <= K)%nat -> Kd (S K) = Kturn K + Kd K.
Proof. intro H. destruct K as [|K]; [lia|reflexivity]. Qed.
Definition frB (K j : nat) : list N := map (fun i => N.of_nat (6 * Lp (K + i) + 2)) (seq 1 j).
Lemma frB_S K j : frB K (S j) = frB K j ++ [N.of_nat (6 * Lp (K + S j) + 2)].
Proof. unfold frB. rewrite seq_S, map_app. reflexivity. Qed.
Lemma fresh_block Q : (6 + 3 * freshN Q + 2)%N = N.of_nat (6 * Lp Q + 2).
Proof. unfold freshN, fresh. pose proof (Lp_pos Q). lia. Qed.
Lemma fresh_le Q : (freshN Q <= 2 * LpN Q)%N.
Proof. unfold freshN, fresh. rewrite LpN_eq. lia. Qed.
End lin3e24_law.

Module lin3e24_coord.
Import lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3d25_comp lin3d25_train lin3d27_death lin3e9_unit lin3e9_inv lin3e24_law lin3d18_frame
 lin3d14_kappa lin3c1_entry.
Local Open Scope Z_scope.
Lemma cQ_Kturn P : (1 <= P)%nat -> Z.of_nat (cQ (S P)) = Kturn P - Uout P.
Proof.
  intro HP. pose proof (Lp_ge5 P HP) as Hl.
  destruct (UO_step P t1 (2 * Lp P - 1) (or_intror eq_refl) ltac:(lia)) as (c & E & _ & HR).
  replace (2 * Lp P - 1 - 1)%nat with (2 * Lp P - 2)%nat in E, HR by lia.
  rewrite (lin3d26_debris.Ul_top P HP) in E. unfold Kturn, Uout.
  unfold cQ. replace (S P - 1)%nat with P by lia.
  assert (EX : lin3s3_fdesc.phiOF P (2 * lin3e0_fastphi.LpF P - 1) = phiO P (2 * Lp P - 1)).
  { rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp P) - 1)%N with (N.of_nat (2 * Lp P - 1)) by lia. apply lin3s3_fdesc.phiOF_eq. }
  rewrite EX, HR. lia.
Qed.
Lemma bOf_UO P s : (1 <= P)%nat -> (s <= 2 * LpN (S P))%N ->
  Z.of_N (bOf (S P) s) = UO (S P) t1 (N.to_nat s) + Kturn P - Uout P.
Proof.
  intros HP Hs. rewrite LpN_eq in Hs. unfold bOf. rewrite uE_zero, !N2Z.inj_add, !nat_N_Z, (cQ_Kturn P HP).
  pose proof (usedFN_eq (FO (S P) t1) (N.to_nat s) (N.to_nat s)) as EU. rewrite N2Nat.id in EU. rewrite EU, nat_N_Z.
  assert (HF : famOK (FO (S P) t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO (S P) t1) (N.to_nat s) HF ltac:(cbn [maxS]; lia)) as H1.
  unfold encF, phiF in H1. cbn [fst snd] in H1. unfold UO. rewrite H1. change (Z.of_nat 0) with 0. lia.
Qed.
Lemma Kturn_mod4 K : (1 <= K)%nat -> exists k, Kturn K = 4 * k.
Proof.
  intro HK. pose proof (Lp_ge5 K HK). unfold Kturn. rewrite <- (lin3d26_debris.Ul_top K HK).
  destruct (Ul_phiO_mod4 K t1 (2 * Lp K - 1) (or_intror eq_refl) ltac:(lia)) as [k E]. exists (Z.of_nat k). exact E.
Qed.
Lemma Uout_mod4 K : exists k, Uout K = 4 * k.
Proof.
  pose proof (Lp_pos K). unfold Uout.
  destruct (Ul_phiO_mod4 K t1 (2 * Lp K - 2) (or_intror eq_refl) ltac:(lia)) as [k E]. exists (Z.of_nat k). exact E.
Qed.
Lemma Kd_mod4 K : exists k, Kd K = 4 * k.
Proof.
  induction K as [|K IH]; [exists 0; reflexivity|]. destruct K as [|K]; [exists 2; reflexivity|].
  destruct IH as [k1 E1]. destruct (Kturn_mod4 (S K) ltac:(lia)) as [k2 E2].
  exists (k2 + k1). rewrite (Kd_S (S K) ltac:(lia)). lia.
Qed.
End lin3e24_coord.

Module lin3d25_train_p1.
Import lin3t_round lin3d14_kappa lin3d25_comp lin3d25_train.
Local Open Scope nat_scope.
Lemma muZ_S P : (2 ^ muZ (S P) = 4 * 2 ^ muZ P)%Z.
Proof.
  unfold muZ. replace (Z.of_nat (2 * S P + 3)) with (Z.of_nat (2 * P + 3) + 2)%Z by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.
Theorem stepB_y P (y : Z) H : (stepm P (y - Kturn P) H + Kturn P = 4 * y + (Z.of_nat H - 2 ^ muZ (S P)) + cA (S P))%Z.
Proof.
  rewrite stepm_eq, muZ_S. unfold Kturn, cA.
  destruct (cA_eq_cB P t1 (or_intror eq_refl)) as [E _]. lia.
Qed.
End lin3d25_train_p1.

Module lin3e24_law_p1.
Import lin3d25_comp lin3d25_train lin3d27_death lin3e24_law.
Local Open Scope Z_scope.
Import lin3b1_jump lin3d16_comp lin3d25_window lin3d39_inst lin3m2_rcfg.
Lemma window_low K : (1 <= K)%nat -> Kd K + Tthr K = 2 * Z.of_N (LpN K) + 4.
Proof.
  intro H. rewrite <- KdF_eq, <- TN_eq. destruct K; [lia|].
  unfold KdF, death_cost, TN. rewrite lin3e0_fastphi.LpF_eq. lia.
Qed.
Theorem Cdef_const K : (1 <= K)%nat -> 3 * Kd K + cA K - 2 ^ muZ K = 12.
Proof.
  intro H. rewrite (cAN_eq K H). unfold cAN. rewrite TN_eq.
  pose proof (window_low K H) as W. rewrite LpN_eq in W. pose proof (lin3d26_hand.six_Lp K). lia.
Qed.
End lin3e24_law_p1.
