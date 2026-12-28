(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval e26_to_e34_link e27_to_e38_up
 e35_to_e702_origin e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e36_deb lin3e37_winc.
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
Notation cOvK ka := (Z.of_nat (lin3m3_ovf.cOvN (2 * S (PK ka) + 2))).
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
  intros Hu Hb. pose proof (hcr0_K ka Hk) as Hc.
  pose proof (YzF_upper (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (PE8K ka) u ltac:(lia) Hc Hu) as HU.
  pose proof Br_le as HB.
  set (t := reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) in *.
  assert (E5 : 4 ^ Z.of_nat (2 * S (PK ka) + 2) = 256 * (4 ^ Z.of_nat (PK ka) * 4 ^ Z.of_nat (PK ka))).
  { replace (Z.of_nat (2 * S (PK ka) + 2)) with (4 + (Z.of_nat (PK ka) + Z.of_nat (PK ka))) by lia.
    rewrite !Z.pow_add_r by lia. reflexivity. }
  rewrite E5. set (a := 4 ^ Z.of_nat (PK ka)) in *.
  assert (Hat : a * (4 * t) <= a * a) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Haa : a <= a * a) by nia.
  replace (128 * a * t) with (32 * (a * (4 * t))) in HU by ring. lia.
Qed.
End Scal.
End lin3e37_lean.

Module lin3e38_sz.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e17_law lin3e20_zone lin3e27_merge
 lin3e35_kap lin3e35_cst lin3e35_hcr lin3e35_size lin3e37_winc.
Local Open Scope N_scope.
Lemma tail10 n : (2 <= n)%nat -> cellsW (blkN n (N.of_nat n + 10)) = N.of_nat n + 2.
Proof.
  induction n as [|n IH]; [lia|]. intros Hn. destruct n as [|n]; [lia|]. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S (S n))). assert (21 <= LpN (S (S n))) by (apply LpN_ge21; lia).
  rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma tail11 n : (2 <= n)%nat -> cellsW (blkN n (N.of_nat n + 11)) = N.of_nat n + 1.
Proof.
  induction n as [|n IH]; [lia|]. intros Hn. destruct n as [|n]; [lia|]. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S (S n))). assert (21 <= LpN (S (S n))) by (apply LpN_ge21; lia).
  rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma tail12 n : (2 <= n)%nat -> cellsW (blkN n (N.of_nat n + 12)) = N.of_nat n.
Proof.
  induction n as [|n IH]; [lia|]. intros Hn. destruct n as [|n]; [lia|]. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S (S n))). assert (21 <= LpN (S (S n))) by (apply LpN_ge21; lia).
  rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma LpN_ge85 k : (3 <= k)%nat -> 85 <= LpN k.
Proof. intro H. destruct k as [|[|[|k]]]; try lia. rewrite !LpN_S. pose proof (LpN_pos k). lia. Qed.
Lemma kapP_famJ k c n j : (3 <= k)%nat -> 1 <= c -> c <= 3 -> j <= 12 -> N.of_nat n + c + j = 46 * LpN k + 15 ->
  kapG c n = N.of_nat n - N.of_nat k + cellsW (blkN k (N.of_nat k + j)).
Proof.
  intros Hk Hc1 Hc3 Hj E. pose proof (LpN_lin k) as Hl. pose proof (LpN_ge85 k Hk) as H85.
  replace n with ((n - (k + 3)) + S (S (S k)))%nat by lia.
  rewrite kapG_split by (try rewrite !LpN_S; lia).
  rewrite (blkN_C (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_D (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_B k) by (rewrite !LpN_S; lia).
  cbn [cellsW ccl]. rewrite !LpN_S.
  replace (64 * LpN k + 21) with (4 * (4 * (4 * LpN k + 1) + 1) + 1) by lia.
  match goal with |- context [blkN k ?r] => replace r with (N.of_nat k + j) by lia end.
  lia.
Qed.
Definition RegSz (n : nat) : Prop :=
  (976 <= n)%nat /\ kapG 3 n = N.of_nat n + 2 /\ kapG 2 n = N.of_nat n + 1 /\ kapG 1 n = N.of_nat n /\ kapG 1 (S n) = N.of_nat n + 2.
Section KapK.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let P2 := Pnx (PK ka).
Lemma P2_l : N.of_nat P2 = 46 * LpN ka + 2.
Proof.
  unfold P2, Pnx, PK, P0K, lK. replace ka with (S (ka - 1)) at 2 by lia. rewrite LpN_S. lia.
Qed.
Theorem regP : RegSz P.
Proof.
  split; [exact (P_ge ka Hk)|]. split; [rewrite <- kap_kapG; exact (kap_K ka Hk)|]. split; [exact (kap2_K ka Hk)|].
  split; [exact (kap1_K ka Hk)|exact (kap1_qK ka Hk)].
Qed.
Theorem regP2 : RegSz P2.
Proof.
  pose proof P2_l as E. pose proof (LpN_lin ka) as Hl. pose proof (LpN_ge85 ka Hk) as H85.
  split; [lia|]. split; [|split; [|split]].
  - rewrite (kapP_famJ ka 3 P2 10) by lia. rewrite tail10 by lia. lia.
  - rewrite (kapP_famJ ka 2 P2 11) by lia. rewrite tail11 by lia. lia.
  - rewrite (kapP_famJ ka 1 P2 12) by lia. rewrite tail12 by lia. lia.
  - rewrite (kapP_famJ ka 1 (S P2) 11) by lia. rewrite tail11 by lia. lia.
Qed.
Theorem kap3_PE1K : kapG 3 (2 * P + 3) = N.of_nat (2 * P + 3) + 1.
Proof.
  rewrite (kapE_fam (ka - 1) 3 (2 * P + 3) 4) by (unfold P, PK, P0K, lK; lia).
  rewrite tail4 by lia. unfold P, PK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia.
Qed.
End KapK.
Local Open Scope Z_scope.
Section Reg.
Variable n : nat.
Hypothesis HR : RegSz n.
Let Hn : (976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Let H3 : kapG 3 n = (N.of_nat n + 2)%N. Proof. exact (proj1 (proj2 HR)). Qed.
Let H2 : kapG 2 n = (N.of_nat n + 1)%N. Proof. exact (proj1 (proj2 (proj2 HR))). Qed.
Let H1 : kapG 1 n = N.of_nat n. Proof. exact (proj1 (proj2 (proj2 (proj2 HR)))). Qed.
Let Hq : kapG 1 (S n) = (N.of_nat n + 2)%N. Proof. exact (proj2 (proj2 (proj2 (proj2 HR)))). Qed.
Theorem AP_R : AP n = 6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10.
Proof. rewrite (AP_closed n ltac:(lia)). rewrite kap_kapG, H3. lia. Qed.
Theorem KU_R : KU n = 24 * Z.of_N (LpN n) - 9 * Z.of_nat n - 4.
Proof. rewrite (KU_closed n ltac:(lia)). rewrite kap_kapG, H3. lia. Qed.
Theorem KR_R : KR n = 24 * Z.of_N (LpN n) - 9 * Z.of_nat n - 4.
Proof. rewrite (KR_KU n ltac:(lia)). exact KU_R. Qed.
Theorem cQ_R : cQ (S n) = 4%nat.
Proof. pose proof (cQ_gen n ltac:(lia)) as E. rewrite H2, H3 in E. lia. Qed.
Theorem psiO_R : psi (FO (S n) tE) 0 = - (7 * Z.of_nat (S n) + 14).
Proof. rewrite psiO_gen. rewrite Hq. lia. Qed.
Theorem UoN_R : lin3d25_window.UoN n = 6 * Z.of_N (LpN n) - 6.
Proof. rewrite (UoN_gen n ltac:(lia)). rewrite H1, H3. lia. Qed.
Theorem KdC_R : lin3s6_kd.KdC n = 2 * Z.of_N (LpN n) - 3 * Z.of_nat n + 2.
Proof. rewrite (KdC_gen n ltac:(lia)). rewrite H1. lia. Qed.
Theorem UK_R : lin3d25_window.UoN n + lin3s6_kd.KdC n = 8 * Z.of_N (LpN n) - 3 * Z.of_nat n - 4.
Proof. rewrite UoN_R, KdC_R. lia. Qed.
Theorem Cw_R : Cw (S n) true = - 12 * Z.of_N (LpN n) - 3 * Z.of_nat n - 16.
Proof.
  unfold Cw, Kc, offR. cbn [isOdd levF baseF tlen tc length regN N.eqb].
  rewrite psiO_R, uE_zero, cQ_R. rewrite LpN_S. lia.
Qed.
Theorem D0_R : 2 * 4 ^ Z.of_nat (S n) - (KR n + Cw (S n) true) + Z.of_N (6 * LpN n - 6) = 12 * Z.of_nat n + 16.
Proof. rewrite Cw_R, KR_R, pow4_L. pose proof (LpN_pos n). lia. Qed.
Theorem hhbc_R : psi (FO (S n) tE) (LpN (S n) + 1) - psi (FO (S n) tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF (S n) t1)
                 + Z.of_nat (cQ (S n)) + 96 + 4 ^ Z.of_nat n - (12 * Z.of_nat n + 16) < KR n.
Proof.
  rewrite psiO_L1_gen, psiO_R, uE_zero, cQ_R, H1, KR_R.
  pose proof (pow4_L n) as EQ. rewrite Nat2Z.inj_succ, Z.pow_succ_r in EQ by lia. rewrite LpN_S.
  revert EQ. generalize (4 ^ Z.of_nat n). intros A EQ. lia.
Qed.
Lemma A_big : 1000000 <= 4 ^ Z.of_nat n.
Proof.
  assert (HA : 4 ^ 976 <= 4 ^ Z.of_nat n) by (apply Z.pow_le_mono_r; lia).
  lia.
Qed.
Lemma L_A : 3 * Z.of_N (LpN n) = 4 * 4 ^ Z.of_nat n - 1.
Proof. pose proof (pow4_L n) as EQ. rewrite Nat2Z.inj_succ, Z.pow_succ_r in EQ by lia. lia. Qed.
Lemma n_A : 12 * Z.of_nat n + 4 <= 4 * 4 ^ Z.of_nat n.
Proof. pose proof L_A. pose proof (LpN_lin n). lia. Qed.
Theorem EzR : PEc (S n) (KR n) true + (4 * Z.of_nat (2 * S n + 2) + 8) - OGc (S n) (KR n) true + KR n
              + (lin3d25_window.UoN n + lin3s6_kd.KdC n) + 8 = 32 * 4 ^ Z.of_nat n - 15 * Z.of_nat n - 26.
Proof.
  pose proof (Ez_exact (S n) (KR n) ltac:(lia)) as E0. replace (S n - 1)%nat with n in E0 by lia.
  rewrite Cw_R in E0. rewrite E0, KR_R, UK_R.
  pose proof (qK_closed n) as EQk. pose proof L_A as EL. rewrite LpN_S.
  rewrite !Nat2Z.inj_succ in EQk. rewrite !Z.pow_succ_r in EQk by lia.
  replace (Z.of_N (4 * LpN n + 1)) with (4 * Z.of_N (LpN n) + 1) by lia.
  revert EQk EL. generalize (Z.of_N (lin3e17_law.qK n)), (4 ^ Z.of_nat n), (Z.of_N (LpN n)). intros qk A L EQk EL. lia.
Qed.
End Reg.
End lin3e38_sz.

Module lin3e38_cyc.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e26_step lin3e27_law lin3e35_kap lin3e37_lean.
Notation CDK ka := (CD (PK ka)).
Notation FFK ka := (lin3e16_child.FF (2 * PK ka + 3)).
Notation PczK ka := (Z.of_nat (2 * PK ka + 3)).
Notation psiO0K ka := (psi (FO (2 * (2 * PK ka + 3) + 3) tE) 0).
Notation uEcQK ka :=
  (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * PK ka + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * PK ka + 3) + 3))).
Notation ccUK ka := (Z.of_nat (debc (2 * PK ka + 3)) + U16' (PK ka)).
Definition L1C (ka : nat) : Prop :=
  0 < ccUK ka /\ 0 <= PEK ka - psiE0K ka + cOvK ka + 4 /\
  15 * FFK ka * (m5K ka - 2 * PE8K ka) <= CDK ka /\ psiO0K ka <= uEcQK ka /\
  15 * (Z.max (Broom (P0K ka)) 4096 - 4) <=
    CDK ka - 15 * FFK ka * (m5K ka - 2 * PE8K ka) + 15 * (OGK ka - PEK ka + 4093) + 5 * (2 * FFK ka + 12 * PczK ka + 55).
End lin3e38_cyc.

Module lin3e38_lvk.
Import lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e17_law lin3e17_bval lin3e27_merge lin3e35_kap lin3e35_hcr lin3e37_winc lin3e38_sz.
Lemma p4_lin n : (5 <= n)%nat -> 100 * Z.of_nat n <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [lia|]. intro H. destruct (Nat.eq_dec n 4) as [->|Hne]; [vm_compute; discriminate|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. specialize (IH ltac:(lia)). lia.
Qed.
Section RegOG.
Variable n : nat.
Hypothesis HR : RegSz n.
Let Hn : (976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Theorem OG_R : 4096 * (4 ^ Z.of_nat n * 4 ^ Z.of_nat n) - 5000 * 4 ^ Z.of_nat n <= 15 * OGc (S n) (KR n) true.
Proof.
  unfold OGc, CB. rewrite (Cw_R n HR). unfold offR. cbn [isOdd levF regN hdd N.eqb].
  replace (S n - 1)%nat with n by lia. rewrite (KR_R n HR).
  pose proof (cK_closed n) as EC. pose proof (qK_closed n) as EQk. pose proof (pow4_L n) as EQ.
  pose proof (LpN_lin n) as Hl.
  assert (E2 : 4 * 4 ^ Z.of_nat (2 * S n - 3) = 4 ^ Z.of_nat n * 4 ^ Z.of_nat n).
  { rewrite <- Z.pow_add_r by lia. replace (4 * 4 ^ Z.of_nat (2 * S n - 3)) with (4 ^ 1 * 4 ^ Z.of_nat (2 * S n - 3)) by lia.
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (E16 : 16 ^ Z.of_nat (S n) = 16 * (4 ^ Z.of_nat n * 4 ^ Z.of_nat n)).
  { change 16 with (4 * 4) at 1. rewrite Z.pow_mul_l. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia. ring. }
  rewrite E16 in EC. rewrite LpN_S.
  rewrite !Nat2Z.inj_succ in *. rewrite !Z.pow_succ_r in * by (clear - Hn;lia).
  change (Z.of_nat 0) with 0.
  pose proof (A_big n HR) as HA.
  replace (Z.of_N (4 * LpN n + 1 + 1)) with (4 * Z.of_N (LpN n) + 2) by lia.
  assert (HPL : 4 * Z.of_nat n + 1 <= Z.of_N (LpN n)) by lia.
  revert EC EQk EQ E2 HA HPL. generalize (4 ^ Z.of_nat (2 * S n - 3)), (lin3e17_law.cK n), (Z.of_N (lin3e17_law.qK n)), (4 ^ Z.of_nat n), (Z.of_N (LpN n)).
  intros A3 c qk A L EC EQk EQ E2 HA HPL.
  assert (HT : 3 * ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16)))
               = (32 * A + 1) * (48 * A - 12 - 36 * Z.of_nat n - 60)) by (replace (48 * A - 12) with (36 * L) by lia; ring).
  assert (HX : 3 * ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16))) <= 1536 * (A * A) + 48 * A).
  { rewrite HT. replace (1536 * (A * A) + 48 * A) with ((32 * A + 1) * (48 * A)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (HAA : 1000000 * A <= A * A) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_opp_l. clear HT.
  revert EC E2 HX HAA. generalize ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16))), (A * A).
  intros X AA EC E2 HX HAA. lia.
Qed.
End RegOG.
End lin3e38_lvk.

Module lin3e38_l1c.
Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e26_step lin3e27_merge lin3e27_law lin3e30_gen lin3e30_e2c lin3e35_kap lin3e35_cst
 lin3e35_hcr lin3e35_size lin3e36_deb lin3e37_lean lin3e38_cyc lin3e38_sz lin3e38_lvk.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let A := 4 ^ Z.of_nat P.
Let HRP : RegSz P. Proof. exact (regP ka Hk). Qed.
Let HRP2 : RegSz (Pnx P). Proof. exact (regP2 ka Hk). Qed.
Theorem U16c_K : U16' P = 8 * Z.of_N (LpN (2 * P + 3)) - 6 * Z.of_nat P - 8.
Proof.
  rewrite U16'_fast, <- U16_fast, (U16_gen (2 * P + 3) ltac:(lia)). unfold P. rewrite (kap3_PE1K ka Hk). lia.
Qed.
Theorem ccU_K : ccUK ka = 8 * Z.of_N (LpN (2 * P + 3)) - 6 * Z.of_nat P - 4.
Proof. fold P. rewrite U16c_K. unfold P. rewrite (debc_cK ka Hk). lia. Qed.
Theorem psiO0_K : psiO0K ka = - (28 * Z.of_nat P + 77).
Proof.
  fold P. replace (2 * (2 * P + 3) + 3)%nat with (S (Pnx P)) by (unfold Pnx; lia). rewrite (psiO_R _ HRP2). unfold Pnx. lia.
Qed.
Theorem uEcQ_K : uEcQK ka = 4.
Proof.
  fold P. replace (2 * (2 * P + 3) + 3)%nat with (S (Pnx P)) by (unfold Pnx; lia). rewrite uE_zero, (cQ_R _ HRP2). reflexivity.
Qed.
Theorem cOvK_4 : cOvK ka = 4.
Proof. rewrite lin3m3_ovf.cOvN_eq, (cOvPE_K ka Hk). reflexivity. Qed.
Theorem psiE0_K : psiE0K ka = - (14 * Z.of_nat P + 36).
Proof. rewrite (psiPE_K ka Hk). fold P. lia. Qed.
Theorem OGPE_K : OGK ka - PEK ka = 8 * Z.of_N (LpN P) + 11 * Z.of_nat P + 42.
Proof.
  pose proof (EzR P HRP) as E. rewrite (UK_R P HRP) in E. pose proof (KR_R P HRP) as EK. pose proof (L_A P HRP) as EL. fold P.
  set (og := OGc (S P) (KR P) true) in *. set (pe := PEc (S P) (KR P) true) in *. clearbody og pe.
  rewrite EK in E. clear EK. revert E EL. generalize (4 ^ Z.of_nat P), (Z.of_N (LpN P)). intros a l E EL. lia.
Qed.
Lemma AA_big : 1000000 * A <= A * A.
Proof. pose proof (A_big P HRP) as HA. fold A in HA. apply Z.mul_le_mono_nonneg_r; lia. Qed.
Theorem PE_ge : 0 <= PEK ka.
Proof.
  pose proof OGPE_K as E. pose proof (OG_R P HRP) as HO. pose proof (L_A P HRP) as EL. pose proof (A_big P HRP) as HA.
  pose proof (p4_lin P ltac:(pose proof (P_ge ka Hk); lia)) as HnA. pose proof AA_big as HAA.
  fold P in E. fold A in HO, EL, HA, HnA. fold P.
  revert E HO HAA. generalize (OGc (S P) (KR P) true), (PEc (S P) (KR P) true), (A * A). intros og pe AA E HO HAA. lia.
Qed.
Lemma FF_A : FFK ka = 1024 * (A * A).
Proof.
  unfold lin3e16_child.FF. fold P. replace (Z.of_nat (2 * P + 3 + 2)) with (5 + (Z.of_nat P + Z.of_nat P)) by lia.
  rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
Lemma m5_A : m5K ka = 1280 * (A * A).
Proof.
  fold P. replace (Z.of_nat (2 * S P + 2)) with (4 + (Z.of_nat P + Z.of_nat P)) by lia.
  rewrite !Z.pow_add_r by lia. fold A. change (4 ^ 4) with 256. ring.
Qed.
Theorem L1C_K : L1C ka.
Proof.
  pose proof (A_big P HRP) as HA. pose proof (L_A P HRP) as EL. fold A in HA, EL.
  pose proof (p4_lin P ltac:(pose proof (P_ge ka Hk); lia)) as HnA. fold A in HnA. pose proof AA_big as HAA.
  assert (HAA0 : 0 <= A * A) by lia.
  split; [|split; [|split; [|split]]].
  - rewrite ccU_K. pose proof (LpN_lin (2 * P + 3)). lia.
  - pose proof PE_ge. rewrite psiE0_K, cOvK_4. lia.
  - rewrite m5_A. unfold CD. rewrite !FF_A. fold P.
    replace (4 * Z.of_nat (2 * S P + 2) + 8) with (8 * Z.of_nat P + 24) by lia.
    replace (Z.of_nat (2 * P + 3) + 3) with (2 * Z.of_nat P + 6) by lia.
    generalize dependent (A * A). intros AA HAA HAA0.
    assert (H1 : 1000000 * 1000000 <= AA) by nia.
    assert (H2 : 1000000 * AA <= AA * AA) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (H3 : 0 <= Z.of_nat P * AA) by (apply Z.mul_nonneg_nonneg; lia).
    replace (15 * (1024 * AA) * (1280 * AA - 2 * (8 * Z.of_nat P + 24))) with (19660800 * (AA * AA) - 245760 * (Z.of_nat P * AA) - 737280 * AA) by ring.
    replace (22 * (1024 * AA) ^ 2 - 120 * (2 * Z.of_nat P + 6) * (1024 * AA + 1) - 127)
      with (23068672 * (AA * AA) - 245760 * (Z.of_nat P * AA) - 737280 * AA - 240 * Z.of_nat P - 847) by ring.
    lia.
  - rewrite psiO0_K, uEcQ_K. lia.
  - pose proof OGPE_K as E. rewrite E, m5_A. unfold CD. rewrite !FF_A. fold P. unfold Broom, B2, lin3e26_step.UK.
    replace (2 * P0K ka + 2)%nat with P by reflexivity.
    rewrite (KR_R P HRP), (UK_R P HRP).
    replace (4 * Z.of_nat (2 * S P + 2) + 8) with (8 * Z.of_nat P + 24) by lia.
    replace (Z.of_nat (2 * P + 3) + 3) with (2 * Z.of_nat P + 6) by lia.
    replace (Z.of_nat (2 * P + 3)) with (2 * Z.of_nat P + 3) by lia.
    assert (ELf : 3 * Z.of_N (LpN (PEof P)) = 1024 * (A * A) - 1).
    { pose proof (pow4_L (2 * P + 4)) as EQ. change (PEof P) with (2 * P + 4)%nat.
      replace (Z.of_nat (S (2 * P + 4))) with (5 + (Z.of_nat P + Z.of_nat P)) in EQ by lia. rewrite !Z.pow_add_r in EQ by lia.
      fold A in EQ. change (4 ^ 5) with 1024 in EQ. lia. }
    revert ELf. generalize (Z.of_N (LpN (PEof P))). intros Lf ELf.
    generalize dependent (Z.of_N (LpN P)). intros L EL. generalize dependent (A * A). intros AA HAA HAA0 ELf.
    assert (H1 : 1000000 * 1000000 <= AA) by nia.
    assert (H2 : 1000000 * AA <= AA * AA) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (H3 : 0 <= Z.of_nat P * AA) by (apply Z.mul_nonneg_nonneg; lia).
    replace (15 * (1024 * AA) * (1280 * AA - 2 * (8 * Z.of_nat P + 24))) with (19660800 * (AA * AA) - 245760 * (Z.of_nat P * AA) - 737280 * AA) by ring.
    replace (22 * (1024 * AA) ^ 2 - 120 * (2 * Z.of_nat P + 6) * (1024 * AA + 1) - 127)
      with (23068672 * (AA * AA) - 245760 * (Z.of_nat P * AA) - 737280 * AA - 240 * Z.of_nat P - 847) by ring.
    lia.
Qed.
End K.
End lin3e38_l1c.

Module lin3e38_k2.
Import lin3b1_jump lin3e9_inv lin3e26_step lin3e27_geo lin3e32_scal lin3e33_lean lin3e34_link lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc
 lin3e37_lean lin3e38_cyc lin3e38_sz lin3e38_l1c Znumtheory.
Local Open Scope Z_scope.
Section SF.
Variables cr K UKv OGt PEt psiE0 cOvv Pcz psiO0 uEcQ ccU Lf : Z.
Definition CONa : Z := 2 * (OGt - PEt) - 2 * K - 2 * UKv + psiE0 - cOvv - ccU + psiO0 - uEcQ + 2 * Lf + 4 * Pcz.
Definition SFa (u : Z) : Z := 4 * reOf cr u + rbF cr u + 4 * rcF cr u + rdF cr u + CONa.
Definition kap2a : Z := (1 - lam2) * (4 + SFa 0) + (SFa 1 - SFa 0) * tauF cr.
Lemma kap2_form c : kap2a + (lam2 - 1) * c = 267911425 * (255 * (c - 4 - CONa) + 10 * cr).
Proof. unfold kap2a, SFa, tauF, T4, rdF, rcF, rbF, lam2. rewrite !reOf_val. ring. Qed.
End SF.
Definition c2z (ka : nat) : Z := - (397 * 4 ^ Z.of_nat ka + Z.of_N (lK ka) + 8).
Definition c2K (ka : nat) : Z := c2z ka mod mZ (ka + 5).
Notation LfK ka := (Z.of_N (LpN (2 * PK ka + 4))).
Notation CONK ka :=
  (CONa (KKv ka) (UKKv ka) (OGK ka) (PEK ka) (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka)).
Definition kap2K (ka : nat) : Z :=
  kap2a (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka) (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka).
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let HRP : RegSz P. Proof. exact (regP ka Hk). Qed.
Lemma FF_Lf : FFK ka = 3 * LfK ka + 1.
Proof. unfold lin3e16_child.FF. rewrite <- pow4_L. f_equal. lia. Qed.
Lemma P_u : 3 * Z.of_nat P = 46 * 4 ^ Z.of_nat ka - 16.
Proof. pose proof (lK_Z ka ltac:(lia)) as E. unfold P, PK, P0K. lia. Qed.
Theorem CON_K : 3 * CONK ka = 54 * Z.of_nat P + 39 - 48 * 4 ^ Z.of_nat (S P) - 8 * 4 ^ Z.of_nat (S (2 * P + 3)) + 2 * 4 ^ Z.of_nat (S (2 * P + 4)).
Proof.
  unfold CONa. rewrite (OGPE_K ka Hk), (ccU_K ka Hk), (psiO0_K ka Hk), (uEcQ_K ka Hk), (cOvK_4 ka Hk), (psiE0_K ka Hk).
  fold P. rewrite (KR_R P HRP), (UK_R P HRP), !pow4_L. lia.
Qed.
End K.
End lin3e38_k2.

Module lin3e127_toti.
Import Znumtheory Zpow_facts lin3b1_jump lin3e9_unit lin3e9_inv lin3e35_kap lin3e38_sz.
Local Open Scope Z_scope.
Lemma AP_R n : RegSz n -> AP n = 6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10.
Proof. intros (Hn & E & _). rewrite (AP_closed n ltac:(lia)), kap_kapG, E. lia. Qed.
End lin3e127_toti.
