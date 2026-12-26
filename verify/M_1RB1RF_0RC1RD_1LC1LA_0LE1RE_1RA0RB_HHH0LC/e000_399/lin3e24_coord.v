From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3d25_comp lin3d25_train lin3d27_death lin3e9_unit lin3e9_inv lin3e24_law lin3d18_frame lin3d14_kappa lin3c1_entry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Lemma UO_top p : (1 <= p)%nat -> UO p t1 (2 * Lp p - 1) = Kturn p.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as Hl. unfold UO.
  assert (HF : famOK (FO p t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO p t1) (2 * Lp p - 1) HF ltac:(cbn [maxS]; lia)) as H1.
  unfold encF, phiF in H1. cbn [fst snd] in H1. rewrite H1.
  pose proof (usedF_eq (FO p t1) (2 * Lp p - 1) (2 * Lp p - 1) HF ltac:(cbn [maxS]; lia) (le_n _)) as E.
  replace (2 * Lp p - 1 - (2 * Lp p - 1))%nat with 0%nat in E by lia.
  rewrite !cellsF_dsum in E. cbn [phiF fst snd] in E. rewrite !len_phiO, dsum_phiO0 in E.
  assert (Hd : (dsum (phiO p (2 * Lp p - 1)) + 1 = 2 + SW (S p))%nat).
  { unfold phiO. replace (2 * Lp p - 1 =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp p - 1 <=? Lp p)%nat with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp p - 1 - Lp p - 1)%nat with (Lp p - (1 + 1))%nat by lia.
    change (SW (S p)) with (SW (1 + p)). rewrite (SW_arun 1 p) by lia. cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia. }
  pose proof (Lp_Z p) as L. rewrite pow4_pow2 in L.
  replace (2 * Z.of_nat (S p)) with (Z.of_nat (2 * p + 3) - 1) in L by lia.
  unfold Kturn, muZ.
  replace (2 ^ Z.of_nat (2 * p + 3)) with (2 * 2 ^ (Z.of_nat (2 * p + 3) - 1))
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold delta. lia.
Qed.
Lemma cQ_Kturn P : (1 <= P)%nat -> Z.of_nat (cQ (S P)) = Kturn P - Uout P.
Proof.
  intro HP. pose proof (Lp_ge5 P HP) as Hl.
  destruct (UO_step P t1 (2 * Lp P - 1) (or_intror eq_refl) ltac:(lia)) as (c & E & _ & HR).
  replace (2 * Lp P - 1 - 1)%nat with (2 * Lp P - 2)%nat in E, HR by lia.
  rewrite (UO_top P HP) in E. unfold Uout.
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
  intro HK. pose proof (Lp_ge5 K HK). rewrite <- (UO_top K HK).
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
