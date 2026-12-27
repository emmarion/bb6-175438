(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c0_to_c0_closure c3_to_d28_climb d27_to_e65_tail d31_to_e16_pi e12_to_e17_bval e16_to_e16_chk e17_to_f74_low e26_to_e485_digits
 e27_to_e28_merge e27_to_xv8_fall e33_to_e36_yz e36_to_e78_old m1_to_m2_reent.
From L3 Require lin3e37_winc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e37_lean.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e26_step lin3e27_merge lin3e32_scal lin3e33_lean lin3e17_law lin3e35_kap lin3e35_hcr
 lin3e36_yz lin3e37_winc.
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
End lin3e37_lean.

Module lin3e33_l2.
Import lin3e9_inv.
Lemma to_N_mod Y h : 0 <= Y -> (Z.to_N Y mod 4 ^ N.of_nat (S h))%N = Z.to_N (Y mod mZ h).
Proof.
  intro HY. unfold mZ. rewrite Z2N.inj_mod by (try apply Z.pow_pos_nonneg; lia). f_equal.
  rewrite Z2N.inj_pow by lia. rewrite <- (nat_N_Z (S h)), N2Z.id. reflexivity.
Qed.
End lin3e33_l2.

Module lin3e115_p10.
Import lin3e35_kap lin3e35_hcr lin3e36_resK lin3e9_inv lin3e35_wok lin3e26_step Znumtheory Zpow_facts lin3e28_cert lin3e32_scal lin3e33_lean
 lin3e33_l2 lin3e37_winc lin3e37_lean.
Local Open Scope Z_scope.
Section P10.
Variable (ka:nat).
Hypothesis Hk : (3 <= ka)%nat.
Notation P := (PK ka).
Notation cr := (crK ka).
Let HP : (1 <= P)%nat. Proof. unfold PK. lia. Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e9_inv.mZ.
Lemma yz1_win (rb rc : Z) : rb mod mZ (hK ka) = clK ka -> rc mod mZ (hK ka) = clK ka ->
  let Yz := AvK ka * reOf cr rc + PEK ka - ((AvK ka + 1) * rb + OGK ka - 4 - KKv ka + 4 * rc - UKKv ka - 4) + PE8K ka in
  0 <= Yz ->
  winC (2 * S P + 2) (ka + 4) (ka + 4) 0 (Z.to_N Yz mod 4 ^ N.of_nat (S (ka + 4))) = true.
Proof.
  intros Hb Hc Yz HY0.
  pose proof (res_K ka Hk) as Hres. pose proof (mZ_pos (hK ka)) as HM.
  assert (Hcc : clK ka mod mZ (hK ka) = clK ka) by (rewrite <- Hb; apply Z.mod_mod; lia).
  pose proof (class_re (hK ka) (clK ka) cr Hres _ Hcc) as Hb0.
  assert (Hc1 : (256 * clK ka + cr) mod mZ (hK ka) = clK ka).
  { replace (256 * clK ka + cr) with (clK ka + (cr + 255 * clK ka)) by ring.
    rewrite Z.add_mod by lia. rewrite Hres, Z.add_0_r, Z.mod_mod by lia. exact Hcc. }
  pose proof (class_re (hK ka) (clK ka) cr Hres _ Hc1) as Hc0.
  set (rb0 := reOf cr (clK ka)) in *. set (rc0 := reOf cr (256 * clK ka + cr)) in *.
  destruct (mj_mZ ka Hk) as [w Ew].
  set (m := 4 ^ Z.of_nat (S (ka + 4))) in *.
  assert (Hm : 0 < m) by (unfold m; apply Z.pow_pos_nonneg; (first [clear - HM Hk rb0 rc0; lia | clear - HM rb0 rc0; lia | lia])).
  assert (D1 : exists t, rb - rb0 = t * m).
  { exists ((rb / mZ (hK ka) - rb0 / mZ (hK ka)) * w).
    pose proof (Z.div_mod rb (mZ (hK ka)) ltac:((clear - HM rb0 rc0; lia))) as E1. pose proof (Z.div_mod rb0 (mZ (hK ka)) ltac:((clear - HM rb0 rc0; lia))) as E2.
    rewrite Hb in E1. rewrite Hb0 in E2. rewrite Ew in E1 at 1. rewrite Ew in E2 at 1.
    revert E1 E2. generalize (rb / mZ (hK ka)), (rb0 / mZ (hK ka)). intros. (clear - E1 E2 Ew HM Hb Hb0 Hk m rb0 rc0; nia). }
  assert (D2 : exists t, rc - rc0 = t * m).
  { exists ((rc / mZ (hK ka) - rc0 / mZ (hK ka)) * w).
    pose proof (Z.div_mod rc (mZ (hK ka)) ltac:((clear - HM rb0 rc0; lia))) as E1. pose proof (Z.div_mod rc0 (mZ (hK ka)) ltac:((clear - HM rb0 rc0; lia))) as E2.
    rewrite Hc in E1. rewrite Hc0 in E2. rewrite Ew in E1 at 1. rewrite Ew in E2 at 1.
    revert E1 E2. generalize (rc / mZ (hK ka)), (rc0 / mZ (hK ka)). intros. (clear - E1 E2 Ew HM Hc Hc0 Hk m rb0 rc0; nia). }
  destruct D1 as [t1 D1]. destruct D2 as [t2 D2].
  assert (EQ : Yz = YzFK ka (clK ka) + (AvK ka * 1021 * t2 - (AvK ka + 1) * t1 - 4 * t2) * m).
  { unfold Yz, YzF. fold rb0 rc0. rewrite !reOf_val.
    replace rb with (rb0 + t1 * m) by (clear - D1 HM Hk m rb0 rc0; lia). replace rc with (rc0 + t2 * m) by (clear - D2 HM Hk m rb0 rc0; lia). ring. }
  rewrite (to_N_mod _ (ka + 4) HY0). change (mZ (ka + 4)) with m.
  rewrite EQ, Z_mod_plus_full. exact (winC_K ka Hk).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e9_inv.mZ.
End P10.
End lin3e115_p10.
