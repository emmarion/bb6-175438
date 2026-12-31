(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c3_to_d16_seeds d18_to_d26_hand d25_to_s5_absorb e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e24_end.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e24_law.
Import lin3k_phi lin3b1_jump lin3d44_partial lin3e24_end.
Local Open Scope Z_scope.
Definition frB (K j : nat) : list N := map (fun i => N.of_nat (6 * Lp (K + i) + 2)) (seq 1 j).
Lemma frB_S K j : frB K (S j) = frB K j ++ [N.of_nat (6 * Lp (K + S j) + 2)].
Proof. unfold frB. rewrite seq_S, map_app. reflexivity. Qed.
Lemma fresh_block Q : (6 + 3 * freshN Q + 2)%N = N.of_nat (6 * Lp Q + 2).
Proof. unfold freshN, fresh. pose proof (Lp_pos Q). lia. Qed.
Lemma fresh_le Q : (freshN Q <= 2 * LpN Q)%N.
Proof. unfold freshN, fresh. rewrite LpN_eq. lia. Qed.
End lin3e24_law.

Module lin3e24_coord.
Import lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3e9_unit lin3d18_frame lin3d14_kappa lin3c1_entry.
Local Open Scope Z_scope.
Lemma cQ_Kturn P : (1 <= P)%nat -> Z.of_nat (cQ (S P)) = Kturn P - Uout P.
Proof.
  intro HP. pose proof (Lp_ge5 P HP) as Hl.
  destruct (UO_step P t1 (2 * Lp P - 1) (or_intror eq_refl) ltac:(lia)) as (c & E & _ & HR).
  replace (2 * Lp P - 1 - 1)%nat with (2 * Lp P - 2)%nat in E, HR by lia.
  rewrite (lin3d26_debris.UO_top P) in E. unfold Kturn, Uout.
  unfold cQ. replace (S P - 1)%nat with P by lia.
  rewrite (lin3e1b_fastphi2.phiONW2_last P), HR. lia.
Qed.
Lemma bOf_UO P s : (1 <= P)%nat -> (s <= 2 * LpN (S P))%N ->
  Z.of_N (bOf (S P) s) = UO (S P) t1 (N.to_nat s) + Kturn P - Uout P.
Proof.
  intros HP Hs. rewrite LpN_eq in Hs. unfold bOf. rewrite !N2Z.inj_add, !nat_N_Z, (cQ_Kturn P HP).
  pose proof (usedFN_eq (FO (S P) t1) (N.to_nat s) (N.to_nat s)) as EU. rewrite N2Nat.id in EU. rewrite EU, nat_N_Z.
  assert (HF : famOK (FO (S P) t1)) by (right; reflexivity).
  rewrite (UO_used (S P) t1 (N.to_nat s) HF ltac:(lia)). change (Z.of_nat 0) with 0. lia.
Qed.
Lemma Kturn_mod4 K : exists k, Kturn K = 4 * k.
Proof.
  pose proof (Lp_pos K). unfold Kturn. rewrite <- (lin3d26_debris.UO_top K).
  destruct (UO_mod4 K t1 (2 * Lp K - 1) (or_intror eq_refl) ltac:(lia)) as [k E]. exists (Z.of_nat k). exact E.
Qed.
Lemma Uout_mod4 K : exists k, Uout K = 4 * k.
Proof.
  destruct (UO_mod4 K t1 (2 * Lp K - 2) (or_intror eq_refl) ltac:(lia)) as [k E]. exists (Z.of_nat k). exact E.
Qed.
Lemma Kd_mod4 K : exists k, Kd K = 4 * k.
Proof.
  induction K as [|K [k1 E1]]; [exists 1; reflexivity|]. destruct (Kturn_mod4 K) as [k2 E2].
  exists (k2 + k1). cbn [Kd]. lia.
Qed.
Lemma toll_mod4 K : exists k, tollL K = 4 * k.
Proof. destruct (Uout_mod4 K) as [u U]. destruct (Kd_mod4 K) as [k E]. exists (u + k). unfold tollL. lia. Qed.
End lin3e24_coord.
