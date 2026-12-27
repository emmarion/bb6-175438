(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d0_to_e12_ret d27_to_e65_tail d31_to_e16_pi d40_to_r20_jumpc
 e12_to_e17_bval e12_to_e40_clsx e16_to_e16_chk e17_to_f74_low e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e33_to_e115_p10
 e33_to_e36_yz e35_to_e702_cancel e40_to_e108_tow m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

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
  pose proof (LpN_lin n) as Hl.
  revert EQ. generalize (4 ^ Z.of_nat n). intros A EQ. lia.
Qed.
Lemma A_big : 1000000 <= 4 ^ Z.of_nat n.
Proof.
  assert (HA : 4 ^ 976 <= 4 ^ Z.of_nat n) by (apply Z.pow_le_mono_r; lia).
  assert (H976 : 1000000 <= 4 ^ 976) by (vm_compute; discriminate). lia.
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

Module lin3e38_lvl.
Import lin3b1_jump lin3s7_blk lin3e20_zone lin3e35_kap lin3e35_cst lin3e38_sz.
Local Open Scope N_scope.
Fixpoint PL (ka i : nat) : nat := match i with O => PK ka | S i' => Pnx (PL ka i') end.
Fixpoint Lm (i : nat) : N := match i with O => 0 | S i' => 4 * Lm i' + 1 end.
Lemma Lm_S i : Lm (S i) = LpN i.
Proof. induction i as [|i IH]; [reflexivity|]. change (Lm (S (S i))) with (4 * Lm (S i) + 1). rewrite IH, LpN_S. reflexivity. Qed.
Lemma LpN_add k i : LpN (k + i) = (3 * Lm i + 1) * LpN k + Lm i.
Proof.
  induction i as [|i IH]; [replace (k + 0)%nat with k by lia; cbn [Lm]; lia|].
  replace (k + S i)%nat with (S (k + i)) by lia. rewrite LpN_S, IH. cbn [Lm]. lia.
Qed.
Lemma Lm_ge i : N.of_nat i <= Lm i.
Proof. induction i as [|i IH]; [cbn; lia|]. cbn [Lm]. lia. Qed.
Lemma Lm_ge5 t : (2 <= t)%nat -> 5 <= Lm t.
Proof. intro H. destruct t as [|[|t]]; try lia. cbn [Lm]. lia. Qed.
Lemma PL_fam ka i : (1 <= ka)%nat -> N.of_nat (PL ka i) + 8 * Lm i = 46 * LpN (ka - 1 + i) + 10.
Proof.
  intro Hk. induction i as [|i IH].
  - replace (ka - 1 + 0)%nat with (ka - 1)%nat by lia. cbn [PL Lm]. unfold PK, P0K, lK. lia.
  - replace (ka - 1 + S i)%nat with (S (ka - 1 + i)) by lia. rewrite LpN_S. cbn [PL Lm]. unfold Pnx. lia.
Qed.
Lemma tailm1 i : (1 <= i)%nat -> cellsW (blkN i (N.of_nat i - 1)) = N.of_nat i + 1.
Proof.
  induction i as [|i IH]; [lia|]. intros _. destruct i as [|i]; [reflexivity|].
  pose proof (LpN_lin (S i)) as Hl. rewrite blkN_D by lia. cbn [cellsW ccl].
  replace (N.of_nat (S (S i)) - 1 - 1) with (N.of_nat (S i) - 1) by lia. rewrite IH by lia. lia.
Qed.
Lemma tailG0 i c : (1 <= i)%nat -> 1 <= c -> c <= 3 ->
  cellsW (blkN (S i) (N.of_nat (S i) + 8 * LpN (i - 1) + 5 - c)) = N.of_nat (S i) + c - 1.
Proof.
  intros Hi Hc1 Hc3. pose proof (LpN_lin (i - 1)) as Hl.
  assert (EL : LpN i = 4 * LpN (i - 1) + 1) by (replace i with (S (i - 1)) at 1 by lia; apply LpN_S).
  rewrite blkN_B by lia. cbn [cellsW ccl].
  replace (N.of_nat (S i) + 8 * LpN (i - 1) + 5 - c - 2 * LpN i - 2) with (N.of_nat i + 2 - c) by lia.
  assert (Hc : c = 1 \/ c = 2 \/ c = 3) by lia. destruct Hc as [->|[->| ->]].
  - replace (N.of_nat i + 2 - 1) with (N.of_nat i + 1) by lia. rewrite tail1 by lia. lia.
  - replace (N.of_nat i + 2 - 2) with (N.of_nat i + 0) by lia. rewrite tail0. lia.
  - replace (N.of_nat i + 2 - 3) with (N.of_nat i - 1) by lia. rewrite tailm1 by lia. lia.
Qed.
Lemma tailG i c : (1 <= i)%nat -> 1 <= c -> c <= 3 -> forall m, (S i <= m)%nat ->
  cellsW (blkN m (N.of_nat m + 8 * LpN (i - 1) + 5 - c)) = N.of_nat m + c - 1.
Proof.
  intros Hi Hc1 Hc3. induction m as [|m IH]; [lia|]. intro Hm.
  destruct (Nat.eq_dec m i) as [->|Hne]; [exact (tailG0 i c Hi Hc1 Hc3)|].
  assert (Hmi : (S i <= m)%nat) by lia.
  assert (HL : N.of_nat m + (8 * LpN (i - 1) + 5 - c) + 1 <= LpN m).
  { replace m with ((i - 1) + (m - (i - 1)))%nat at 2 by lia. rewrite LpN_add.
    pose proof (Lm_ge (m - (i - 1))) as Hg. pose proof (LpN_lin (i - 1)) as Hl.
    assert (H5 : 5 <= Lm (m - (i - 1))) by (apply Lm_ge5; lia).
    assert (HX : 5 * LpN (i - 1) <= Lm (m - (i - 1)) * LpN (i - 1)) by (apply N.mul_le_mono_r; exact H5).
    replace ((3 * Lm (m - (i - 1)) + 1) * LpN (i - 1)) with (3 * (Lm (m - (i - 1)) * LpN (i - 1)) + LpN (i - 1)) by lia.
    revert HX Hg H5. generalize (Lm (m - (i - 1)) * LpN (i - 1)), (Lm (m - (i - 1))). intros X Y HX Hg H5. lia. }
  replace (N.of_nat (S m) + 8 * LpN (i - 1) + 5 - c) with (N.of_nat (S m) + (8 * LpN (i - 1) + 5 - c)) by lia.
  rewrite tail_step by exact HL.
  replace (N.of_nat m + (8 * LpN (i - 1) + 5 - c)) with (N.of_nat m + 8 * LpN (i - 1) + 5 - c) by lia.
  rewrite (IH Hmi). lia.
Qed.
Lemma kapP_famG k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> N.of_nat k + j + 1 <= LpN k -> N.of_nat n + c + j = 46 * LpN k + 15 ->
  kapG c n = N.of_nat n - N.of_nat k + cellsW (blkN k (N.of_nat k + j)).
Proof.
  intros Hk Hc1 Hc3 Hj E. pose proof (LpN_lin k) as Hl.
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
Theorem regPL ka i : (3 <= ka)%nat -> RegSz (PL ka i).
Proof.
  intro Hk. destruct i as [|i]; [exact (regP ka Hk)|].
  pose proof (PL_fam ka (S i) ltac:(lia)) as E. rewrite Lm_S in E.
  set (K := (ka - 1 + S i)%nat) in *. set (n := PL ka (S i)) in *.
  pose proof (LpN_add (ka - 1) (S i)) as EK. fold K in EK. rewrite Lm_S in EK.
  pose proof (LpN_lin (ka - 1)) as Hl. pose proof (LpN_ge21 (ka - 1) ltac:(lia)) as H21.
  pose proof (Lm_ge (S i)) as Hg. rewrite Lm_S in Hg.
  assert (HX : 21 * LpN i <= LpN i * LpN (ka - 1)) by (rewrite (N.mul_comm (LpN i)); apply N.mul_le_mono_r; exact H21).
  replace ((3 * LpN i + 1) * LpN (ka - 1)) with (3 * (LpN i * LpN (ka - 1)) + LpN (ka - 1)) in EK by lia.
  assert (HKi : (S (S i) <= K)%nat) by (unfold K; lia).
  assert (HK2 : (2 <= K)%nat) by lia.
  assert (Hi1 : (1 <= S i)%nat) by lia.
  pose proof (tailG (S i) 3 Hi1 ltac:(lia) ltac:(lia) K HKi) as T3.
  pose proof (tailG (S i) 2 Hi1 ltac:(lia) ltac:(lia) K HKi) as T2.
  pose proof (tailG (S i) 1 Hi1 ltac:(lia) ltac:(lia) K HKi) as T1.
  replace (S i - 1)%nat with i in T3, T2, T1 by lia.
  revert EK HX. generalize (LpN i * LpN (ka - 1)). intros X EK HX.
  split; [lia|]. split; [|split; [|split]].
  - rewrite (kapP_famG K 3 n (8 * LpN i + 5 - 3)) by lia.
    replace (N.of_nat K + (8 * LpN i + 5 - 3)) with (N.of_nat K + 8 * LpN i + 5 - 3) by lia. rewrite T3. lia.
  - rewrite (kapP_famG K 2 n (8 * LpN i + 5 - 2)) by lia.
    replace (N.of_nat K + (8 * LpN i + 5 - 2)) with (N.of_nat K + 8 * LpN i + 5 - 2) by lia. rewrite T2. lia.
  - rewrite (kapP_famG K 1 n (8 * LpN i + 5 - 1)) by lia.
    replace (N.of_nat K + (8 * LpN i + 5 - 1)) with (N.of_nat K + 8 * LpN i + 5 - 1) by lia. rewrite T1. lia.
  - rewrite (kapP_famG K 1 (S n) (8 * LpN i + 5 - 2)) by lia.
    replace (N.of_nat K + (8 * LpN i + 5 - 2)) with (N.of_nat K + 8 * LpN i + 5 - 2) by lia. rewrite T2. lia.
Qed.
End lin3e38_lvl.

Module lin3e30_e2c.
Import lin3e16_chk lin3e27_law.
Lemma U16'_fast P : U16' P = U16c (2 * P + 3) 4.
Proof. unfold U16'. rewrite U16c_eq. reflexivity. Qed.
End lin3e30_e2c.

Module lin3e34_link.
Import lin3e26_step lin3e33_lean.
Section Link.
Variable cr : Z.
Definition rbF (u : Z) : Z := reOf cr (reOf cr u).
Definition rcF (u : Z) : Z := reOf cr (256 * reOf cr u + cr).
Definition rdF (u : Z) : Z := reOf cr (rcF u).
Definition tauF : Z := T4 cr 0.
End Link.
End lin3e34_link.

Module lin3e38_cyc.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e26_step lin3e27_law lin3e34_link lin3e35_kap lin3e35_hcr lin3e37_lean.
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
Import lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e12_unit2 lin3e12_inv2 lin3e17_law lin3e17_bval lin3e27_merge lin3e28_merge
 lin3e35_kap lin3e35_hcr lin3e37_winc lin3e34_tr lin3e38_sz.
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
  assert (HL : 3 * L = 4 * A - 1) by lia.
  assert (HT : 3 * ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16)))
               = (32 * A + 1) * (48 * A - 12 - 36 * Z.of_nat n - 60)) by (replace (48 * A - 12) with (36 * L) by lia; ring).
  assert (HX : 3 * ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16))) <= 1536 * (A * A) + 48 * A).
  { rewrite HT. replace (1536 * (A * A) + 48 * A) with ((32 * A + 1) * (48 * A)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (HAA : 1000000 * A <= A * A) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_opp_l. clear HT.
  revert EC E2 HX HAA. generalize ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16))), (A * A).
  intros X AA EC E2 HX HAA. lia.
Qed.
Theorem LvK_R h c lam kap ent k0 : 2 <= lam -> Wok2 n h c = true ->
  mwin ent n k0 h (Z.to_N ((12 * Z.of_nat n + 16 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true ->
  LvK n h c lam kap (Z.of_N (RloN2 n)) ((4 ^ Z.of_nat n - (12 * Z.of_nat n + 16)) / 4) ent k0 (12 * Z.of_nat n + 16).
Proof.
  intros Hlam HW Hwin.
  pose proof (A_big n HR) as HA. pose proof (L_A n HR) as EL. pose proof (p4_lin n ltac:(clear - Hn; lia)) as HnA.
  pose proof (KR_R n HR) as EK. pose proof (UK_R n HR) as EU. pose proof (AP_R n HR) as EAP. pose proof OG_R as HOG.
  set (A := 4 ^ Z.of_nat n) in *. set (D := 12 * Z.of_nat n + 16) in *.
  set (M := (A - D) / 4).
  assert (HM1 : 4 * M <= A - D) by (unfold M; apply Z.mul_div_le; lia).
  assert (HM0 : 0 <= M) by (unfold M; apply Z.div_pos; unfold D; (clear - A D EL HA HnA;lia)).
  assert (ES : 4 ^ Z.of_nat (S n) = 4 * A) by (unfold A; rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  unfold LvK. fold A. fold D.
  split; [clear - Hn; lia|]. split; [exact Hlam|]. split; [exact HW|]. split; [clear; lia|].
  split.
  { intros r [Hr1 Hr2]. unfold RangeZ2. rewrite EAP, ES. unfold RloN2 in *. unfold D in *. clear - A EL HA Hn Hr1 Hr2 M;lia. }
  split.
  { intros r [Hr1 Hr2]. rewrite EK. unfold D in *. clear - A EL HA Hn Hr2 M;lia. }
  split.
  { unfold D. symmetry. exact (D0_R n HR). }
  split; [exact Hwin|]. split.
  { unfold D, A. exact (hhbc_R n HR). }
  split; [unfold D; (clear - D Hn;lia)|]. split; [lia|]. split.
  { assert (HAA : 1000000 * A <= A * A) by (apply Z.mul_le_mono_nonneg_r; (clear - A HA;lia)).
    revert HOG HAA. generalize (OGc (S n) (KR n) true), (A * A). intros OG AA HOG HAA. rewrite EK, EU. unfold D in *. lia. }
  split; [rewrite EK, EU; unfold D in *; lia|]. split; [rewrite EU; unfold D in *; lia|].
  rewrite lin3e0_fastphi.LpF_eq. unfold D in *. lia.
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
Proof. rewrite lin3s10_core.cOvNC_eq, lin3m3_ovf.cOvN_eq, (cOvPE_K ka Hk). reflexivity. Qed.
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
Theorem hres2_K : (kap2K ka + (lam2 - 1) * c2K ka) mod mZ (ka + 5) = 0.
Proof.
  pose proof (P_ka ka Hk) as HPk. fold P in HPk.
  set (m := mZ (ka + 5)).
  assert (Hm : m = 4 ^ Z.of_nat (S (ka + 5))) by reflexivity.
  assert (Hm0 : 0 < m) by apply mZ_pos.
  pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka) (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka)
                (c2z ka)) as EF.
  fold (kap2K ka) in EF. pose proof CON_K as EC. pose proof P_u as EP. pose proof (lK_Z ka ltac:(lia)) as El.
  destruct (pow_divide ka Hk 4 (Z.of_nat (S (ka + 5))) (Z.of_nat (S P)) ltac:(lia)) as [t1 E1].
  destruct (pow_divide ka Hk 4 (Z.of_nat (S (ka + 5))) (Z.of_nat (S (2 * P + 3))) ltac:(lia)) as [t2 E2].
  destruct (pow_divide ka Hk 4 (Z.of_nat (S (ka + 5))) (Z.of_nat (S (2 * P + 4))) ltac:(lia)) as [t3 E3].
  assert (E4 : exists t4, 2 ^ Z.of_nat (PbK ka) = t4 * m).
  { exists (2 ^ (Z.of_nat (PbK ka) - 2 * Z.of_nat (S (ka + 5)))). rewrite Hm.
    replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia. rewrite <- Z.pow_add_r by (unfold PbK, P, PK in *; lia).
    f_equal. lia. }
  destruct E4 as [t4 E4]. rewrite <- Hm in E1, E2, E3.
  assert (E3X : 3 * (kap2K ka + (lam2 - 1) * c2z ka) = m * (267911425 * (255 * (48 * t1 + 8 * t2 - 2 * t3) + 30600 * t4))).
  { rewrite EF. unfold c2z, crK.
    revert EC EP El E1 E2 E3 E4.
    generalize (CONK ka), (4 ^ Z.of_nat (S P)), (4 ^ Z.of_nat (S (2 * P + 3))), (4 ^ Z.of_nat (S (2 * P + 4))), (2 ^ Z.of_nat (PbK ka)),
      (4 ^ Z.of_nat ka), (Z.of_N (lK ka)), (Z.of_nat P).
    intros CN Q Qc Qf W u l p EC EP El E1 E2 E3 E4. subst Q Qc Qf W. lia. }
  unfold c2K. fold m.
  pose proof (Z.div_mod (c2z ka) m ltac:(lia)) as DM.
  rewrite Hm. apply (mod3 (Z.of_nat (S (ka + 5))) _ 0 (267911425 * (255 * (48 * t1 + 8 * t2 - 2 * t3) + 30600 * t4) - 3 * (lam2 - 1) * (c2z ka / m)));
    [(clear - Hk Hm0 m;lia)| |rewrite <- Hm; (clear - Hm0 m;lia)].
  rewrite <- Hm.
  replace (c2z ka mod m) with (c2z ka - m * (c2z ka / m)) by lia.
  revert E3X. generalize (kap2K ka), (c2z ka), (c2z ka / m), (267911425 * (255 * (48 * t1 + 8 * t2 - 2 * t3) + 30600 * t4)). unfold lam2.
  intros k c d T E3X. lia.
Qed.
End K.
End lin3e38_k2.

Module lin3e127_toti.
Import Znumtheory Zpow_facts lin3b1_jump lin3e9_unit lin3e9_inv lin3e35_kap lin3e38_sz.
Local Open Scope Z_scope.
Lemma AP_R n : RegSz n -> AP n = 6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10.
Proof. intros (Hn & E & _). rewrite (AP_closed n ltac:(lia)), kap_kapG, E. lia. Qed.
End lin3e127_toti.

Module lin3e36_cyc.
Import lin3e27_law lin3e30_e2c lin3e35_kap lin3e35_cst.
Lemma hu16_K ka : 0 <= U16' (PK ka).
Proof. rewrite U16'_fast. apply hu16c_gen. lia. Qed.
End lin3e36_cyc.

Module lin3e40_lvg.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_inv2 lin3e11_inv lin3e16_child lin3e18_geo
 lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e28_merge lin3e28_cert lin3e30_carry lin3e32_lv2 lin3e27_inv lin3e34_tr lin3e38_up
 lin3e15_ucls lin3e15_cross lin3e15_inst lin3e40_cross.
Definition ClsOb (cl : ucl) : Prop := uOK cl = true /\ URun cl /\ (ue cl <= 100)%N.
Definition LandOb (cl : ucl) (P h : nat) (c lo M : Z) : Prop :=
  forall r, r mod mZ h = c -> lo <= r <= M -> LandG cl P (Z.to_N r).
Definition LvG (cl : ucl) (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z) : Prop :=
  (2 <= P)%nat /\ 2 <= lam /\ ClsOb cl /\ 0 <= lo /\
  LandOb cl P h c lo M /\ (forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r) /\
  D0 = 2 * 4 ^ Z.of_nat (S P) - (KR P + Cw (S P) true) + Z.of_N (6 * LpN P - 6) /\
  mwin ent P k0 h (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true /\
  psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P))
    + 96 + 4 ^ Z.of_nat P - D0 < KR P /\
  0 <= D0 /\ D0 + 4 * M <= 4 ^ Z.of_nat P /\
  KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) + 4104 <= OGc (S P) (KR P) true /\
  0 <= KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) /\ 0 <= lin3d25_window.UoN P + lin3s6_kd.KdC P /\
  (4096 <= 6 * lin3e0_fastphi.LpF P)%N.
Lemma ClsOb_cfz : ClsOb ucfz.
Proof. split; [vm_compute; reflexivity|]. split; [exact ucfz_run|]. vm_compute. discriminate. Qed.
Theorem LvK_LvG P h c lam kap lo M ent k0 D0 : LvK P h c lam kap lo M ent k0 D0 -> LvG ucfz P h c lam kap lo M ent k0 D0.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7). split; [exact H1|]. split; [exact H2|]. split; [exact ClsOb_cfz|].
  split; [exact H4|]. split; [|split; [exact H6|exact H7]].
  intros r Hr Hb. assert (H0 : 0 <= r) by (clear - H4 Hb; lia).
  apply LandP2_G. apply (Wok2_land P h c); [exact H3|rewrite Z2N.id by exact H0; exact Hr|rewrite Z2N.id by exact H0; exact (H5 r Hb)].
Qed.
Theorem LandOb_W cl P h c lo M : WokG (AP P) cl P h c = true -> 0 <= lo -> (forall r, lo <= r <= M -> RangeZG cl P r) ->
  LandOb cl P h c lo M.
Proof.
  intros HW Hlo Hrng r Hr Hb. assert (H0 : 0 <= r) by (clear - Hlo Hb; lia).
  apply (WokG_land cl P h c); [exact HW|rewrite Z2N.id by exact H0; exact Hr|rewrite Z2N.id by exact H0; exact (Hrng r Hb)].
Qed.
Definition crossed (cl : ucl) (P : nat) (lo M r : Z) (rs : list Z) (Gx : N) : Prop :=
  let l := newL P r rs in
  CrossG [cl] P r (gapsOf P rs ++ [Gx]) /\ trR (KR P) r (map gz (gapsOf P rs)) = l /\
  rAt (KR P) r (map gz (gapsOf P rs)) = last l 0 /\ lo <= last l 0 <= M /\
  removelast (trR (KR P) r (map gz (gapsOf P rs ++ [Gx]))) = l /\
  rAt (KR P) r (map gz (gapsOf P rs ++ [Gx])) = gz Gx + 4 * last l 0 - KR P.
Section LvGI.
Variable cl : ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := 128 * 4 ^ Z.of_nat P.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let UKv := lin3d25_window.UoN P + lin3s6_kd.KdC P.
Let OG := OGc q K true.
Let PEv := PEc q K true.
Let MR := MRof P M.
Let HP : (2 <= P)%nat. Proof. exact (proj1 HKc). Qed.
Let Hlam : 2 <= lam. Proof. exact (proj1 (proj2 HKc)). Qed.
Let HCl : ClsOb cl. Proof. exact (proj1 (proj2 (proj2 HKc))). Qed.
Let Hlo0 : 0 <= lo. Proof. exact (proj1 (proj2 (proj2 (proj2 HKc)))). Qed.
Let HLand : LandOb cl P h c lo M. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HKc))))). Qed.
Let Hgap : forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))). Qed.
Let HD : D0 = 2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6).
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))). Qed.
Let Hwin : mwin ent P k0 h (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))). Qed.
Let Hhbc : psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))). Qed.
Let HD0 : 0 <= D0. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))). Qed.
Let HMb : D0 + 4 * M <= 4 ^ Z.of_nat P.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))). Qed.
Let HOG : K + UKv + 4104 <= OG.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))). Qed.
Let HKU : 0 <= K + UKv.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))))). Qed.
Let HUK : 0 <= UKv.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))))). Qed.
Let HL6 : (4096 <= L6)%N.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))))). Qed.
Let Hok : uOK cl = true. Proof. exact (proj1 HCl). Qed.
Let Hrun : URun cl. Proof. exact (proj1 (proj2 HCl)). Qed.
Let He : (ue cl <= 100)%N. Proof. exact (proj2 (proj2 HCl)). Qed.
Let He4 : (ue cl <= 4096)%N. Proof. clear - He. lia. Qed.
Let B0 := B0of P M.
Local Notation lvOf := (lin3e34_tr.lvOf P).
Local Notation InvL := (lin3e34_tr.InvL P h c lam kap lo M).
Local Notation First := (lin3e34_tr.First h c lam kap lo).
Local Notation capS := (lin3e34_tr.capS lam kap M).
Local Notation newL := (lin3e34_tr.newL P).
Lemma CrU_step rz G2 Gs : rz mod mZ h = c -> lo <= rz <= M -> (4096 <= G2)%N ->
  CrossG [cl] P (gz G2 + 4 * rz - KR P) Gs -> CrossG [cl] P rz (G2 :: Gs).
Proof.
  intros Hr Hb HG HC. cbn [CrossG]. assert (H0 : 0 <= rz) by (clear - Hb Hlo0; lia).
  split; [exact H0|]. split; [|split; assumption].
  exists cl. split; [left; reflexivity|exact (HLand rz Hr Hb)].
Qed.
Lemma A_nonnegG : 0 <= A.
Proof. unfold A. assert (0 <= 4 ^ Z.of_nat P) by (apply Z.pow_nonneg; lia). lia. Qed.
Lemma crossG_core rs r Gx : TrGL h c lam kap lo M rs -> First r rs -> capS r rs -> (4096 <= Gx)%N ->
  let l := newL r rs in
  CrossG [cl] P r (gapsOf P rs ++ [Gx]) /\ TrGL h c lam kap lo M l /\ length l = S (length rs) /\
  trR K r (map gz (gapsOf P rs)) = l /\
  rAt K r (map gz (gapsOf P rs)) = last l 0 /\ last l 0 mod mZ h = c /\ lo <= last l 0 <= M /\
  removelast (trR K r (map gz (gapsOf P rs ++ [Gx]))) = l /\
  rAt K r (map gz (gapsOf P rs ++ [Gx])) = gz Gx + 4 * last l 0 - K /\
  (exists tl, l = r :: tl).
Proof.
  intros HT (Hr & Hlo & Haff) Hcap HGx l.
  pose proof (e27_trail_next1 P h c lam kap lo M Hlam (CrossG [cl] P) (fun _ => I) CrU_step Hgap rs r Gx HT Hr Haff Hlo Hcap HGx)
    as (C1 & C2 & C3 & _).
  assert (EG : map gz (gapsOf P rs) = map (gOut K) rs).
  { apply (gzL_gapsOf P h c lam kap lo M Hgap). destruct HT as (_ & H2 & _). exact H2. }
  fold K in C2, C3. rewrite EG in C2, C3. change (trR K r (map (gOut K) rs)) with l in C2, C3.
  assert (Hne : l <> []) by (intro E; rewrite E in C3; discriminate).
  destruct C2 as (T1 & T2 & T3 & T4).
  assert (EL : rAt K r (map gz (gapsOf P rs)) = last l 0) by (rewrite EG; unfold l, lin3e34_tr.newL; symmetry; apply trR_last).
  split; [exact C1|]. split; [exact (conj T1 (conj T2 (conj T3 T4)))|]. split; [exact C3|].
  split; [rewrite EG; reflexivity|]. split; [exact EL|].
  split; [exact (Forall_last_ne _ 0 l T1 Hne)|]. split; [exact (Forall_last_ne _ 0 l T2 Hne)|].
  split; [rewrite map_app; cbn [map]; rewrite lin3e11_inv.trR_snoc, EG; reflexivity|].
  split; [rewrite map_app; cbn [map]; rewrite lin3e32_lv2.rAt_snoc, EL; reflexivity|].
  unfold l, lin3e34_tr.newL. apply trR_hd.
Qed.
Lemma GI_big rs Gx ob : lin3e34_tr.GI P M (rs, Gx, None, ob) -> K + UKv + 4104 <= Z.of_N Gx.
Proof.
  cbn [lin3e34_tr.GI]. destruct ob; [exact (fun H => H)|]. unfold B0of. fold K UKv MR. generalize (MR + 4), K, UKv. clear. intros. lia.
Qed.
Theorem step_place X r rs Gx ob z : lin3e34_tr.GI P M (rs, Gx, None, ob) -> crossed cl P lo M r rs Gx ->
  let l := newL r rs in
  let g' := Z.to_N (gz Gx + 4 * last l 0 - K - UKv) in
  AscV P X r (lvOf (rs, Gx, None, ob) :: z) (Z.to_N X) (lvOf (l, L6, Some g', ob) :: z) /\
  lin3e34_tr.GI P M (l, L6, Some g', ob).
Proof.
  intros HG HC l g'.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  pose proof (GI_big _ _ _ HG) as HGx.
  pose proof HC as (C1 & C4 & C5 & C7 & C8 & C9).
  fold l in C4, C5, C7, C8, C9. fold K in C4, C5, C8, C9.
  assert (Hl0 : 0 <= last l 0) by (clear - C7 Hlo0; lia).
  pose proof (ascV_placeG cl P X r (gapsOf P rs ++ [Gx]) ob z Hok Hrun He4 HP1 C1) as HA. cbv zeta in HA.
  fold K in HA. rewrite C8, C9 in HA. rewrite <- (KR_KU P HP1) in HA. fold K UKv in HA.
  assert (Hre : 0 <= gz Gx + 4 * last l 0 - K - UKv) by (unfold gz; clear - HGx Hl0; lia).
  split.
  - exact (HA ltac:(clear - Hre HUK; lia) Hre).
  - cbn [lin3e34_tr.GI]. unfold g'.
    destruct ob as [gf|]; (split; [reflexivity|]).
    + rewrite <- (Z2N.id _ Hre) in Hre. unfold gz in *. clear - HGx Hl0. lia.
    + cbn [lin3e34_tr.GI] in HG. unfold B0, B0of in HG. fold K UKv MR in HG. unfold gz. fold MR. revert HG. generalize (MR + 4). clear - Hl0. intros. lia.
Qed.
Theorem step_merge X r rs g z : lin3e34_tr.GI P M (rs, L6, Some g, None) -> crossed cl P lo M r rs L6 ->
  let l := newL r rs in
  let rl := last l 0 in
  merged cl P K r rl (gapsOf P rs) ->
  let own := Z.to_N ((A + 1) * rl + OG) in
  let gB := Z.to_N (Z.of_N g - 4 - (A * rl + PEv - psi (FE PE tE) 0) - Z.of_nat (cOv PE)) in
  AscV P X r (lvOf (rs, L6, Some g, None) :: z) (Z.to_N X) (lvOf (removelast l, own, None, Some gB) :: z) /\
  lin3e34_tr.GI P M (removelast l, own, None, Some gB).
Proof.
  intros HG HC l rl C6 own gB. cbn [lin3e34_tr.GI] in HG. destruct HG as (_ & Hg & Hroom).
  pose proof HC as (C1 & C4 & C5 & C7 & C8 & C9).
  fold l in C4, C5, C7. fold K in C4, C5. fold rl in C5, C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  pose proof A_nonnegG as HA0.
  assert (HArl : A * rl <= A * M) by (apply Z.mul_le_mono_nonneg_l; [exact HA0|exact (proj2 C7)]).
  assert (HArl0 : 0 <= A * rl) by (apply Z.mul_nonneg_nonneg; assumption).
  pose proof (asc_merge_of cl P ltac:(clear - HP; lia) K X r rl (gapsOf P rs) g z C6 Hg) as HA.
  rewrite C4 in HA. fold A q PE OG PEv in HA.
  assert (B2 : 0 <= (A + 1) * rl + OG) by (clear - HArl0 Hl0 HOG HKU; lia).
  assert (B3 : A * rl + PEv - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4).
  { fold MR in Hroom. revert Hroom HArl. unfold MR, MRof. fold A q K PE PEv. generalize (A * rl), (A * M), (psi (FE PE tE) 0), (cOv PE), PEv. clear. intros. lia. }
  split; [exact (HA B2 B3)|].
    cbn [lin3e34_tr.GI]. unfold own. rewrite (Z2N.id _ B2). clear - HArl0 Hl0 HOG. lia.
Qed.
Theorem step_carry X r rs g gf z Y1 z' : lin3e34_tr.GI P M (rs, L6, Some g, Some gf) -> crossed cl P lo M r rs L6 ->
  let l := newL r rs in
  let rl := last l 0 in
  merged cl P K r rl (gapsOf P rs) ->
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  child_ok P Yz ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  lin3e34_tr.GI P M (removelast l, (Y1 - 2)%N, None, None).
Proof.
  intros HG HC l rl C6 psiEd Yz HWc y Hy HU Psi15 X2 b2 EX2 Eb2 HAV HB.
  cbn [lin3e34_tr.GI] in HG. destruct HG as (_ & Hg).
  pose proof HC as (C1 & C4 & C5 & C7 & C8 & C9).
  fold l in C4, C5, C7. fold K in C4, C5. fold rl in C5, C7.
  assert (HY1 : (2 <= Y1)%N).
  { revert HB. unfold B0, B0of. fold K UKv MR. generalize (MR + 4). clear - HKU. intros. lia. }
  pose proof (asc_carry_of cl P ltac:(clear - HP; lia) K X r rl (gapsOf P rs) g gf z Y1 z' C6 Hg HWc Hy HU X2 b2 EX2 Eb2 HAV HY1) as HA.
  rewrite C4 in HA.
  exact (conj HA HB).
Qed.
Lemma lvG_merged rs r : TrGL h c lam kap lo M rs -> First r rs -> capS r rs ->
  crossed cl P lo M r rs L6 /\ merged cl P K r (last (newL r rs) 0) (gapsOf P rs).
Proof.
  intros HT HF HC. destruct (crossG_core rs r L6 HT HF HC HL6) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & _).
  split; [exact (conj C1 (conj C4 (conj C5 (conj C7 (conj C8 C9)))))|].
  intros s n G Hs Er. subst r. rewrite <- C5.
  apply (mergeU_core cl Hok Hrun He P HP ent k0 h c K D0 eq_refl HD Hwin Hhbc (gapsOf P rs) s n G Hs C1).
  - fold K in C5. rewrite C5. clear - HD0 HMb C7 Hlo0. lia.
  - fold K in C5. rewrite C5. exact C6.
Qed.
Theorem lvG_place X r rs Gx ob z : InvL (rs, Gx, None, ob) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let g' := Z.to_N (gz Gx + 4 * last l 0 - K - UKv) in
  AscV P X r (lvOf (rs, Gx, None, ob) :: z) (Z.to_N X) (lvOf (l, L6, Some g', ob) :: z) /\
  InvL (l, L6, Some g', ob) /\ (exists tl, l = r :: tl).
Proof.
  intros [HT HG] HF HC l g'. cbn [fst] in HT. pose proof (GI_big _ _ _ HG) as HGx.
  destruct (crossG_core rs r Gx HT HF HC ltac:(clear - HGx HKU; lia)) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
  destruct (step_place X r rs Gx ob z HG (conj C1 (conj C4 (conj C5 (conj C7 (conj C8 C9)))))) as [A1 A2].
  split; [exact A1|]. split; [exact (conj C2 A2)|exact C10].
Qed.
Theorem lvG_merge X r rs g z : InvL (rs, L6, Some g, None) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let rl := last l 0 in
  let own := Z.to_N ((A + 1) * rl + OG) in
  let gB := Z.to_N (Z.of_N g - 4 - (A * rl + PEv - psi (FE PE tE) 0) - Z.of_nat (cOv PE)) in
  AscV P X r (lvOf (rs, L6, Some g, None) :: z) (Z.to_N X) (lvOf (removelast l, own, None, Some gB) :: z) /\
  InvL (removelast l, own, None, Some gB) /\ match removelast l with [] => True | x :: _ => x = r end.
Proof.
  intros [HT HG] HF HC l rl own gB. cbn [fst] in HT. destruct (lvG_merged rs r HT HF HC) as [C1 CM].
  destruct (crossG_core rs r L6 HT HF HC HL6) as (_ & C2 & _ & _ & _ & _ & _ & _ & _ & tl & C10).
  destruct (step_merge X r rs g z HG C1 CM) as [A1 A2]. split; [exact A1|]. split.
  - split; [cbn [fst]; rewrite removelast_firstn_len; apply TrGL_firstn; exact C2|exact A2].
  - unfold l. rewrite C10. apply hd_removelast.
Qed.
Theorem lvG_carry_by X r rs g gf z Y1 z' : InvL (rs, L6, Some g, Some gf) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let rl := last l 0 in
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  child_ok P Yz ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  InvL (removelast l, (Y1 - 2)%N, None, None) /\ match removelast l with [] => True | x :: _ => x = r end.
Proof.
  intros [HT HG] HF HC l rl psiEd Yz HWc y Hy HU Psi15 X2 b2 EX2 Eb2 HAV HB. cbn [fst] in HT. destruct (lvG_merged rs r HT HF HC) as [C1 CM].
  destruct (crossG_core rs r L6 HT HF HC HL6) as (_ & C2 & _ & _ & _ & _ & _ & _ & _ & tl & C10).
  destruct (step_carry X r rs g gf z Y1 z' HG C1 CM HWc Hy HU X2 b2 EX2 Eb2 HAV HB) as [A1 A2]. split; [exact A1|]. split.
  - split; [cbn [fst]; rewrite removelast_firstn_len; apply TrGL_firstn; exact C2|exact A2].
  - unfold l. rewrite C10. apply hd_removelast.
Qed.
Theorem lvG_carry X r rs g gf z (kc0 jc kk : nat) Y1 z' : InvL (rs, L6, Some g, Some gf) -> First r rs -> capS r rs ->
  debB Pc = true ->
  let l := newL r rs in
  let rl := last l 0 in
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  winC PE kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) = true ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  InvL (removelast l, (Y1 - 2)%N, None, None) /\ match removelast l with [] => True | x :: _ => x = r end.
Proof.
  intros HI HF HC Hd l rl psiEd Yz H0 H5 HW. exact (lvG_carry_by X r rs g gf z Y1 z' HI HF HC (cert_child P kc0 jc kk _ Hd H0 H5 HW)).
Qed.
Theorem lvG_top X r : 0 <= r -> Z.max 4100 (MR + 4) <= r - UKv ->
  let g' := Z.to_N (r - UKv) in
  AscV P X r [] (Z.to_N X) [lvOf ([], L6, Some g', None)] /\ InvL ([], L6, Some g', None).
Proof.
  intros Hr Hg g'. assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  split.
  - exact (ascV_nil P X r HP1 ltac:(fold UKv; clear - Hg; lia) Hr).
  - split; [apply TrGL_nil|]. cbn [lin3e34_tr.GI]. fold K UKv MR. split; [reflexivity|]. unfold g'. revert Hg. generalize (MR + 4). clear. intros. lia.
Qed.
End LvGI.
Section UpG.
Variable cl : ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Variables (K UKv A OG PEt psiE0 cOvv MR B0 PE8 m5 CDv FFc Pcz psiO0 uEcQ ccU : Z) (L6 : N) (PEn : nat).
Hypothesis EK : K = KR P.
Hypothesis EUK : UKv = lin3d25_window.UoN P + lin3s6_kd.KdC P.
Hypothesis EA : A = 128 * 4 ^ Z.of_nat P.
Hypothesis EOG : OG = OGc (S P) (KR P) true.
Hypothesis EPEt : PEt = PEc (S P) (KR P) true.
Hypothesis EpsiE : psiE0 = psi (FE (2 * S P + 2) tE) 0.
Hypothesis EcOv : cOvv = Z.of_nat (lin3m2_ahalf.cOv (2 * S P + 2)).
Hypothesis EMR : MR = MRof P M.
Hypothesis EB0 : B0 = B0of P M.
Hypothesis EL6 : L6 = (6 * lin3e0_fastphi.LpF P)%N.
Hypothesis EPEn : PEn = (2 * S P + 2)%nat.
Hypothesis EPE8 : PE8 = 4 * Z.of_nat (2 * S P + 2) + 8.
Hypothesis Em5 : m5 = 5 * 4 ^ Z.of_nat (2 * S P + 2).
Hypothesis ECD : CDv = CD P.
Hypothesis EFF : FFc = FF (2 * P + 3).
Hypothesis EPcz : Pcz = Z.of_nat (2 * P + 3).
Hypothesis EpsiO : psiO0 = psi (FO (2 * (2 * P + 3) + 3) tE) 0.
Hypothesis EuE : uEcQ = Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3)).
Hypothesis EccU : ccU = Z.of_nat (debc (2 * P + 3)) + U16' P.
Hypothesis Hdeb : debB (2 * P + 3) = true.
Hypothesis HU16 : 0 <= U16' P.
Variable up : Z -> Z -> list lev -> option (N * list lev).
Hypothesis up_ok : forall X r z Y1 z', up X r z = Some (Y1, z') -> AscV (Pnx P) X r z Y1 z'.
Variables kc0 jc kk : nat.
Local Notation upL := (lin3e38_up.upL lam kap M K UKv A OG PEt psiE0 cOvv MR B0 PE8 m5 CDv FFc Pcz psiO0 uEcQ ccU L6 PEn up kc0 jc kk).
Local Notation capSb := (lin3e38_up.capSb lam kap M).
Local Notation newLv := (lin3e38_up.newLv K).
Local Notation zoneOf := (lin3e38_up.zoneOf P).
Local Notation PreZ := (lin3e38_up.PreZ P h c lam kap lo M).
Local Notation capSb_ok := (lin3e38_up.capSb_ok lam kap M).
Local Notation newLv_eq := (lin3e38_up.newLv_eq P K EK).
Theorem upG_ok X r lv z3 Y1 lv' z3' : upL X r lv z3 = Some (Y1, lv', z3') -> PreZ r lv ->
  AscV P X r (zoneOf lv z3) Y1 (zoneOf (Some lv') z3') /\ InvL P h c lam kap lo M lv' /\
  match rsOf lv' with [] => True | x :: _ => x = r end.
Proof.
  unfold lin3e38_up.upL. destruct lv as [[[[rs Gx] oa] ob]|].
  - intros H [HI HF]. cbn [rsOf fst] in HF. destruct oa as [g|].
    + assert (EGx : Gx = L6).
      { destruct HI as [_ HG]. cbn [GI] in HG. rewrite EL6. destruct ob; destruct HG as [E _]; exact E. }
      subst Gx. destruct ob as [gf|].
      *
        cbv zeta in H.
        set (l := newLv r rs) in *. set (rl := last l 0) in *.
        set (psiEd := A * rl + PEt) in *. set (g4 := Z.of_N g - 4) in *.
        set (Yz := psiEd - g4 + PE8) in *. set (y := Z.of_N gf - ccU) in *.
        set (Psi15 := CDv - 30 * FFc * (psiEd - g4)) in *.
        set (EX := Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + g4) + 5 * (2 * FFc + 12 * Pcz + 55)) in *.
        set (EB := Psi15 - 15 * psiO0 + 15 * uEcQ) in *.
        set (X3 := 6 + EX / 15) in *. set (b3 := EB / 15) in *.
        match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
        destruct (up X3 (y - b3) z3) as [[Y3 z3'']|] eqn:EU; [|discriminate].
        destruct (B0 <=? Z.of_N (Y3 - 2)) eqn:EB0'; [|discriminate]. apply Z.leb_le in EB0'.
        apply andb_prop in Eb as [Eb B7]. apply andb_prop in Eb as [Eb B6]. apply andb_prop in Eb as [Eb B5].
        apply andb_prop in Eb as [Eb B4]. apply andb_prop in Eb as [Eb B3]. apply andb_prop in Eb as [B1 B2].
        apply Z.leb_le in B2, B3, B5. apply Z.eqb_eq in B6, B7.
        assert (E1 : Z.to_N X = Y1) by congruence.
        assert (E2 : (removelast l, (Y3 - 2)%N, @None N, @None N) = lv') by congruence.
        assert (E3 : z3'' = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
        assert (EXd : 15 * (X3 - 6) = EX).
        { unfold X3. pose proof (Z.div_mod EX 15 ltac:(clear;lia)) as DM. rewrite B6 in DM. clear - DM. lia. }
        assert (EBd : 15 * b3 = EB).
        { unfold b3. pose proof (Z.div_mod EB 15 ltac:(clear;lia)) as DM. rewrite B7 in DM. clear - DM. lia. }
        pose proof (up_ok _ _ _ _ _ EU) as HN.
        rewrite EL6 in HI.
        pose proof (lvG_carry cl P h c lam kap lo M ent k0 D0 HKc X r rs g gf z3 kc0 jc kk Y3 z3'' HI HF (capSb_ok r rs B1) Hdeb) as HA.
        cbv zeta in HA. rewrite <- newLv_eq in HA. fold l in HA. fold rl in HA.
        rewrite <- EA, <- EOG, <- EPEt, <- EPE8, <- Em5, <- ECD, <- EFF, <- EPcz, <- EpsiO, <- EuE, <- EPEn, <- EB0, <- EL6 in HA.
        fold psiEd g4 Yz Psi15 in HA.
        assert (Ey : Z.of_N gf - Z.of_nat (debc (2 * P + 3)) - U16' P = y) by (unfold y; rewrite EccU; clear; lia).
        rewrite Ey in HA.
        destruct (HA B2 B3 B4 B5 HU16 X3 b3 EXd EBd HN EB0') as (A1 & A2' & A3).
        split; [exact A1|]. split; [exact A2'|exact A3].
      *
        cbv zeta in H. destruct (capSb r rs) eqn:B1; [|discriminate].
        assert (E1 : Z.to_N X = Y1) by congruence.
        assert (E2 : (removelast (newLv r rs), Z.to_N ((A + 1) * last (newLv r rs) 0 + OG), @None N,
                      Some (Z.to_N (Z.of_N g - 4 - (A * last (newLv r rs) 0 + PEt - psiE0) - cOvv))) = lv') by congruence.
        assert (E3 : z3 = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
        rewrite EL6 in HI.
        pose proof (lvG_merge cl P h c lam kap lo M ent k0 D0 HKc X r rs g z3 HI HF (capSb_ok r rs B1)) as HA.
        cbv zeta in HA. rewrite <- newLv_eq in HA.
        rewrite <- EA, <- EOG, <- EPEt, <- EpsiE, <- EcOv, <- EL6 in HA.
        destruct HA as (A1 & A2' & A3). split; [exact A1|]. split; [exact A2'|exact A3].
    +
      cbv zeta in H. destruct (capSb r rs) eqn:B1; [|discriminate].
      assert (E1 : Z.to_N X = Y1) by congruence.
      assert (E2 : (newLv r rs, L6, Some (Z.to_N (gz Gx + 4 * last (newLv r rs) 0 - K - UKv)), ob) = lv') by congruence.
      assert (E3 : z3 = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
      pose proof (lvG_place cl P h c lam kap lo M ent k0 D0 HKc X r rs Gx ob z3 HI HF (capSb_ok r rs B1)) as HA.
      cbv zeta in HA. rewrite <- newLv_eq in HA. rewrite <- EK, <- EUK, <- EL6 in HA.
      destruct HA as (A1 & A2' & tl & A3). split; [exact A1|]. split; [exact A2'|].
      cbn [rsOf fst]. rewrite A3. reflexivity.
  -
    intros H _. destruct z3; [|discriminate].
    destruct ((0 <=? r) && (Z.max 4100 (MR + 4) <=? r - UKv))%bool eqn:Eb; [|discriminate].
    assert (E1 : Z.to_N X = Y1) by congruence.
    assert (E2 : (@nil Z, L6, Some (Z.to_N (r - UKv)), @None N) = lv') by congruence.
    assert (E3 : @nil lev = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
    apply andb_prop in Eb as [B1 B2]. apply Z.leb_le in B1, B2. rewrite EMR, EUK in B2.
    pose proof (lvG_top cl P h c lam kap lo M ent k0 D0 HKc X r B1 B2) as HA. cbv zeta in HA.
    rewrite <- EUK, <- EL6 in HA. destruct HA as [A1 A2'].
    split; [exact A1|]. split; [exact A2'|exact I].
Qed.
End UpG.
End lin3e40_lvg.

Module lin3e38_inv.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e30_carry
 lin3e30_e2c lin3e34_tr lin3e34_link lin3e35_kap lin3e35_cst lin3e35_hcr lin3e36_deb lin3e38_up lin3e38_cyc.
Definition upP (P : nat) (lam kap M : Z) (up : Z -> Z -> list lev -> option (N * list lev)) (kc0 jc kk : nat) :
  Z -> Z -> option lst -> list lev -> option (N * lst * list lev) :=
  upL lam kap M (KR P) (lin3d25_window.UoN P + lin3s6_kd.KdC P) (128 * 4 ^ Z.of_nat P) (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
      (psi (FE (2 * S P + 2) tE) 0) (Z.of_nat (lin3m2_ahalf.cOv (2 * S P + 2))) (MRof P M) (B0of P M)
      (4 * Z.of_nat (2 * S P + 2) + 8) (5 * 4 ^ Z.of_nat (2 * S P + 2)) (CD P) (lin3e16_child.FF (2 * P + 3)) (Z.of_nat (2 * P + 3))
      (psi (FO (2 * (2 * P + 3) + 3) tE) 0)
      (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3)))
      (Z.of_nat (debc (2 * P + 3)) + U16' P) (6 * lin3e0_fastphi.LpF P)%N (2 * S P + 2)%nat up kc0 jc kk.
Theorem upP_ok P h c lam kap lo M ent k0 D0 up kc0 jc kk : LvK P h c lam kap lo M ent k0 D0 ->
  (forall X r z Y1 z', up X r z = Some (Y1, z') -> AscV (Pnx P) X r z Y1 z') ->
  forall X r lv z3 Y1 lv' z3', upP P lam kap M up kc0 jc kk X r lv z3 = Some (Y1, lv', z3') -> PreZ P h c lam kap lo M r lv ->
  AscV P X r (zoneOf P lv z3) Y1 (zoneOf P (Some lv') z3') /\ InvL P h c lam kap lo M lv' /\
  match rsOf lv' with [] => True | x :: _ => x = r end.
Proof.
  intros HK Hup X r lv z3 Y1 lv' z3' H HPre.
  assert (HP1 : (1 <= 2 * P + 3)%nat) by lia.
  assert (HU : 0 <= U16' P) by (rewrite U16'_fast; apply hu16c_gen; lia).
  exact (lin3e40_lvg.upG_ok lin3e15_inst.ucfz P h c lam kap lo M ent k0 D0 (lin3e40_lvg.LvK_LvG P h c lam kap lo M ent k0 D0 HK) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
           eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (debB_all _ HP1) HU up Hup
           kc0 jc kk X r lv z3 Y1 lv' z3' H HPre).
Qed.
End lin3e38_inv.

Module lin3e40_chk.
Import lin3e20_zone lin3e27_law lin3e30_carry lin3e30_e2c lin3e34_tr lin3e35_cst lin3e36_deb lin3e38_up lin3e38_inv lin3e40_lvg.
Theorem upPG_ok cl P h c lam kap lo M ent k0 D0 up kc0 jc kk : LvG cl P h c lam kap lo M ent k0 D0 ->
  (forall X r z Y1 z', up X r z = Some (Y1, z') -> AscV (Pnx P) X r z Y1 z') ->
  forall X r lv z3 Y1 lv' z3', upP P lam kap M up kc0 jc kk X r lv z3 = Some (Y1, lv', z3') -> PreZ P h c lam kap lo M r lv ->
  AscV P X r (zoneOf P lv z3) Y1 (zoneOf P (Some lv') z3') /\ InvL P h c lam kap lo M lv' /\
  match rsOf lv' with [] => True | x :: _ => x = r end.
Proof.
  intros HK Hup X r lv z3 Y1 lv' z3' H HPre.
  assert (HP1 : (1 <= 2 * P + 3)%nat) by lia.
  assert (HU : 0 <= U16' P) by (rewrite U16'_fast; apply hu16c_gen; lia).
  exact (upG_ok cl P h c lam kap lo M ent k0 D0 HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
           eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (debB_all _ HP1) HU up Hup
           kc0 jc kk X r lv z3 Y1 lv' z3' H HPre).
Qed.
End lin3e40_chk.
