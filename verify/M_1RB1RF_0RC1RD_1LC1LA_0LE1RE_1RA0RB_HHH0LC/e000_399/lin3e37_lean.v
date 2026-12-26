From L3 Require lin3d25_window lin3e0_fastphi lin3s10_core lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e26_step lin3e27_merge lin3e32_scal lin3e33_lean lin3e17_law lin3e35_kap lin3e35_hcr lin3e36_yz lin3e37_winc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma YzF_nonneg cr K UKv Av OGt PEt PE8 u : 1 <= Av -> 0 <= cr -> 0 <= PEt + PE8 - OGt + 8 + K + UKv -> 0 <= u ->
  0 <= YzF cr K UKv Av OGt PEt PE8 u.
Proof.
  intros HA Hc HB Hu.
  assert (H0 : 0 <= YzF cr K UKv Av OGt PEt PE8 0).
  { assert (Ht : cr <= Av * cr) by nia.
    replace (YzF cr K UKv Av OGt PEt PE8 0) with (1046525 * (Av * cr) - 4104 * cr + (PEt + PE8 - OGt + 8 + K + UKv))
      by (unfold YzF; rewrite !reOf_val; ring).
    lia. }
  exact (Z.le_trans _ _ _ H0 (YzF_mono cr K UKv Av OGt PEt PE8 0 u (aY_gen cr K UKv Av OGt PEt PE8 HA) Hu)).
Qed.
Lemma YzF_upper cr K UKv Av OGt PEt PE8 u : 0 <= Av -> 0 <= cr -> 0 <= u ->
  YzF cr K UKv Av OGt PEt PE8 u <= Av * reOf cr (reOf cr (256 * u + cr)) + (PEt + PE8 - OGt + 8 + K + UKv).
Proof.
  intros HA Hc Hu.
  assert (H1 : 0 <= reOf cr u) by (rewrite reOf_val; lia).
  assert (H2 : 0 <= reOf cr (256 * u + cr)) by (rewrite reOf_val; lia).
  assert (H3 : 0 <= Av * reOf cr u) by (apply Z.mul_nonneg_nonneg; lia).
  unfold YzF. lia.
Qed.
Notation KKv ka := (KR (PK ka)).
Notation UKKv ka := (lin3d25_window.UoN (PK ka) + lin3s6_kd.KdC (PK ka)).
Notation AvK ka := (128 * 4 ^ Z.of_nat (PK ka)).
Notation OGK ka := (OGc (S (PK ka)) (KR (PK ka)) true).
Notation PEK ka := (PEc (S (PK ka)) (KR (PK ka)) true).
Notation PE8K ka := (4 * Z.of_nat (2 * S (PK ka) + 2) + 8).
Notation m5K ka := (5 * 4 ^ Z.of_nat (2 * S (PK ka) + 2)).
Notation psiE0K ka := (psi (FE (2 * S (PK ka) + 2) tE) 0).
Notation cOvK ka := (Z.of_nat (lin3s10_core.cOvNC (2 * S (PK ka) + 2))).
Notation L6K ka := (6 * lin3e0_fastphi.LpF (PK ka))%N.
Notation D0K ka := (12 * Z.of_nat (PK ka) + 16).
Notation m4K ka := (4 ^ Z.of_nat (PK ka)).
Notation YzFK ka := (YzF (crK ka) (KR (PK ka)) (lin3d25_window.UoN (PK ka) + lin3s6_kd.KdC (PK ka)) (128 * 4 ^ Z.of_nat (PK ka))
                         (OGc (S (PK ka)) (KR (PK ka)) true) (PEc (S (PK ka)) (KR (PK ka)) true) (4 * Z.of_nat (2 * S (PK ka) + 2) + 8)).
Section Scal.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Lemma a_ge : 3 * Z.of_nat (PK ka) + 1 <= 4 ^ Z.of_nat (PK ka).
Proof.
  pose proof (LpN_lin (PK ka)) as H. pose proof (LpN_Z (PK ka)) as EL. pose proof (pow4S (PK ka)) as Ep. lia.
Qed.
Lemma Br_pos : 0 <= PEK ka + PE8K ka - OGK ka + 8 + KKv ka + UKKv ka.
Proof. pose proof (Br_K ka Hk) as E. pose proof a_ge. lia. Qed.
Lemma Br_le : PEK ka + PE8K ka - OGK ka + 8 + KKv ka + UKKv ka <= 32 * 4 ^ Z.of_nat (PK ka).
Proof. pose proof (Br_K ka Hk) as E. lia. Qed.
Theorem Yz0_K u : 0 <= u -> 0 <= YzFK ka u.
Proof. intro Hu. apply YzF_nonneg; [apply Av_pos|exact (hcr0_K ka Hk)|exact Br_pos|exact Hu]. Qed.
Theorem Yz5_K u : 0 <= u -> D0K ka + 4 * reOf (crK ka) (reOf (crK ka) (256 * u + crK ka)) <= m4K ka -> 2 * YzFK ka u <= m5K ka.
Proof.
  intros Hu Hb. pose proof (hcr0_K ka Hk) as Hc. pose proof (Av_pos (PK ka)) as HA.
  pose proof (YzF_upper (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (PE8K ka) u ltac:(lia) Hc Hu) as HU.
  pose proof Br_le as HB.
  set (t := reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) in *.
  assert (Ht0 : 0 <= t) by (unfold t; rewrite !reOf_val; lia).
  assert (E5 : 4 ^ Z.of_nat (2 * S (PK ka) + 2) = 256 * (4 ^ Z.of_nat (PK ka) * 4 ^ Z.of_nat (PK ka))).
  { replace (Z.of_nat (2 * S (PK ka) + 2)) with (4 + (Z.of_nat (PK ka) + Z.of_nat (PK ka))) by lia.
    rewrite !Z.pow_add_r by lia. reflexivity. }
  rewrite E5. set (a := 4 ^ Z.of_nat (PK ka)) in *.
  assert (Ha : 1 <= a) by (unfold a; pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia) ltac:(lia)); lia).
  assert (H4 : 4 * t <= a) by lia.
  assert (Hat : a * (4 * t) <= a * a) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Haa : a <= a * a) by nia.
  replace (128 * a * t) with (32 * (a * (4 * t))) in HU by ring. lia.
Qed.
End Scal.
