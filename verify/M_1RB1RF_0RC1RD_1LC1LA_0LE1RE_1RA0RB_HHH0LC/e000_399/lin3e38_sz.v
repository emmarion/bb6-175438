From L3 Require lin3d25_window lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e17_law lin3e20_zone lin3e27_merge lin3e35_kap lin3e35_cst lin3e35_hcr lin3e35_size lin3e37_winc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
