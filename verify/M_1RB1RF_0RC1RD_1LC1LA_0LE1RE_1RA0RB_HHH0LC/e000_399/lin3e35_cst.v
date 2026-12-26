From L3 Require lin3d25_window lin3e0_fastphi lin3e1b_fastphi2 lin3m2_ahalf lin3s6_kd lin3s9_uo.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3e9_unit lin3e9_inv lin3e16_child lin3e16_turn lin3e16_chk lin3e21_pass lin3e21_res lin3e30_gen lin3e35_kap.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma cellsW_le w : (cellsW w <= 3 * N.of_nat (length w))%N.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma kapG_le c n : (kapG c n <= 3 * N.of_nat n)%N.
Proof. unfold kapG. pose proof (cellsW_le (blkN n (LpN n - c))) as H. rewrite blkN_length in H. exact H. Qed.
Local Open Scope Z_scope.
Lemma cells0_gen n : (1 <= n)%nat -> N.of_nat (cellsFN (FO n t1) 0) = (14 + 6 * N.of_nat n + kapG 1 n)%N.
Proof.
  intro Hn. rewrite (cells_fam (FO n t1) 0 (or_intror eq_refl) (N.le_0_l _)).
  unfold hdF, rrF, gB, kapG. cbn [isOdd levF baseF tlen tc length N.eqb]. lia.
Qed.
Theorem UoN_gen n : (1 <= n)%nat ->
  lin3d25_window.UoN n = 6 * Z.of_N (LpN n) - 4 + Z.of_N (kapG 1 n) - Z.of_N (kapG 3 n).
Proof.
  intro Hn. pose proof (LpN_ge5 n Hn) as H5. pose proof (cells0_gen n Hn) as E0. pose proof (cells_sc n Hn) as E1.
  pose proof (kapG_le 3 n) as Hk. pose proof (LpN_lin n) as Hl. rewrite kap_kapG in E1.
  unfold lin3d25_window.UoN, usedFN. rewrite N.sub_diag. unfold scN in E1.
  revert E0 E1. generalize (cellsFN (FO n t1) 0), (cellsFN (FO n t1) (2 * LpN n - 2)). intros a b E0 E1. lia.
Qed.
Lemma SWQ_gen n : N.of_nat (lin3s6_kd.SWQ n) = kapG 1 n.
Proof.
  unfold lin3s6_kd.SWQ. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq, lin3e0_fastphi.LpF_eq.
  apply dsum_dg.
Qed.
Lemma pow_L q : 2 ^ Z.of_nat (2 * q + 3) = 6 * Z.of_N (LpN q) + 2.
Proof.
  induction q as [|q IH]; [reflexivity|]. rewrite LpN_S.
  replace (Z.of_nat (2 * S q + 3)) with (Z.of_nat (2 * q + 3) + 2) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Theorem KdC_gen n : (1 <= n)%nat ->
  lin3s6_kd.KdC n = 2 * Z.of_N (LpN n) - 2 * Z.of_nat n + 2 - Z.of_N (kapG 1 n).
Proof.
  intro Hn. destruct n as [|p]; [lia|]. unfold lin3s6_kd.KdC, lin3s6_kd.geoK.
  rewrite Z.shiftl_1_l, pow_L. pose proof (SWQ_gen (S p)) as E.
  change (lin3s6_kd.SWQ 1) with 2%nat.
  replace (6 * Z.of_N (LpN (S p)) + 2 - 32) with ((2 * Z.of_N (LpN (S p)) - 10) * 3) by lia.
  rewrite Z.div_mul by lia. lia.
Qed.
Theorem cO_gen n : (1 <= n)%nat -> cO n (s0N n) = 6 * Z.of_nat n + 11 + Z.of_N (kapG 3 n).
Proof.
  intro Hn. pose proof (LpN_ge5 n Hn) as H5. unfold cO, s0N, phiON.
  destruct (N.eqb_spec (2 * LpN n - 2) 0); [lia|]. destruct (N.leb_spec (2 * LpN n - 2) (LpN n)); [lia|].
  rewrite blkFast_eq, rl_enc. cbn [dsum length]. rewrite dsum_app, length_app, len_dg, blkN_length. cbn [dsum length].
  replace (2 * LpN n - 2 - LpN n - 1)%N with (LpN n - 3)%N by lia.
  pose proof (dsum_dg (blkN n (LpN n - 3))) as E. unfold kapG. lia.
Qed.
Theorem psiE_gen n : psi (FE (S n) tE) 0 = - (6 * Z.of_nat n + 16 + Z.of_N (kapG 1 n)).
Proof.
  unfold psi. pose proof (cells_fam (FE (S n) tE) 0 (or_introl eq_refl) (N.le_0_l _)) as E.
  unfold hdF, rrF, gB in E. cbn [isOdd levF baseF tlen tc length blkN N.eqb] in E. cbv zeta in E.
  cbn [cellsW ccl] in E. unfold kapG. lia.
Qed.
Theorem psiO_gen n : psi (FO n tE) 0 = - (6 * Z.of_nat n + 13 + Z.of_N (kapG 1 n)).
Proof.
  unfold psi. pose proof (cells_fam (FO n tE) 0 (or_introl eq_refl) (N.le_0_l _)) as E.
  unfold hdF, rrF, gB in E. cbn [isOdd levF baseF tlen tc length N.eqb] in E. unfold kapG. lia.
Qed.
Theorem cQ_gen n : (1 <= n)%nat -> Z.of_nat (cQ (S n)) = Z.of_N (kapG 3 n) + 3 - Z.of_N (kapG 2 n).
Proof.
  intro Hn. pose proof (cQ_cells n Hn) as E. pose proof (cells_sc n Hn) as E1. pose proof (cells_sc1 n Hn) as E2.
  unfold kapG. unfold kap in E1. revert E E1 E2.
  generalize (cellsFN (FO n t1) (scN n + 1)), (cellsFN (FO n t1) (scN n)), (cQ (S n)),
    (cellsW (blkN n (LpN n - 3))), (cellsW (blkN n (LpN n - 2))). intros a b c x y E E1 E2. lia.
Qed.
Theorem cOv_gen n : (Z.of_nat (lin3m2_ahalf.cOv (S n)) + Z.of_N (kapG 1 n) = 2 + Z.of_N (kapG 1 (S n))).
Proof.
  destruct (lin3m2_ahalf.cOv_spec (S n)) as [_ HO]. apply roundT_cells in HO. rewrite !rl_enc in HO.
  unfold phiE in HO. cbn [dsum length tlen tc] in HO. rewrite !dsum_app, !length_app, !len_dg in HO. cbn [dsum length] in HO.
  pose proof (blkN_eq (S n) 0) as B0. pose proof (blkN_eq (S n) (Lp (S n) - 1)) as B1.
  pose proof (LpN_eq (S n)) as EL. pose proof (LpN_pos (S n)) as HLp.
  replace (N.of_nat (Lp (S n) - 1)) with (LpN (S n) - 1)%N in B1 by lia. change (N.of_nat 0) with 0%N in B0.
  rewrite <- B0, <- B1 in HO. rewrite !blkN_length in HO.
  pose proof (dsum_dg (blkN (S n) 0)) as D0. pose proof (dsum_dg (blkN (S n) (LpN (S n) - 1))) as D1.
  unfold kapG. set (w1 := blkN (S n) (LpN (S n) - 1)) in *.
  cbn [blkN N.eqb] in D0. cbv zeta in D0. cbn [cellsW ccl] in D0.
  cbn [blkN N.eqb] in HO. cbv zeta in HO. lia.
Qed.
Lemma LpN_ge21 k : (2 <= k)%nat -> (21 <= LpN k)%N.
Proof. intro H. destruct k as [|[|k]]; try lia. rewrite !LpN_S. pose proof (LpN_pos k). lia. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Let P0 := P0K ka.
Let P := PK ka.
Let l := lK ka.
Lemma P0_l : N.of_nat P0 = (23 * l + 4)%N.
Proof. unfold P0, P0K, l. lia. Qed.
Lemma l_ge : (21 <= l)%N.
Proof. unfold l, lK. apply LpN_ge21. lia. Qed.
Lemma P0_ge : (487 <= P0)%nat.
Proof. pose proof P0_l. pose proof l_ge. lia. Qed.
Theorem kap1_PbK : kapG 1 (S P0) = N.of_nat (S P0).
Proof.
  pose proof P0_l as E. unfold l, lK in E. fold k in E. assert (Hk2 : (2 <= k)%nat) by (unfold k; lia).
  rewrite (kapB_fam k 1 (S P0) 1) by lia.
  rewrite tail1 by lia. pose proof (LpN_lin k). lia.
Qed.
Theorem AP_K : AP P = 6 * Z.of_N (LpN P) - 3 * Z.of_nat P - 10.
Proof. rewrite (AP_closed P ltac:(unfold P, PK; lia)). unfold P. rewrite (kap_K ka Hk). lia. Qed.
Theorem KU_K : KU P = 24 * Z.of_N (LpN P) - 9 * Z.of_nat P - 4.
Proof. rewrite (KU_closed P ltac:(unfold P, PK; lia)). unfold P. rewrite (kap_K ka Hk). lia. Qed.
Theorem KR_K : KR P = 24 * Z.of_N (LpN P) - 9 * Z.of_nat P - 4.
Proof. rewrite (KR_KU P ltac:(unfold P, PK; lia)). exact KU_K. Qed.
Theorem cQ_K : cQ (S P) = 4%nat.
Proof.
  pose proof (cQ_gen P ltac:(unfold P, PK; lia)) as E. unfold P in E.
  rewrite (kap2_K ka Hk), <- kap_kapG, (kap_K ka Hk) in E. unfold P. lia.
Qed.
Theorem psiE_K : psi (FE (S P0) tE) 0 = - (7 * Z.of_nat (S P0) + 12).
Proof. rewrite psiE_gen. unfold P0. rewrite (kap1_P0K ka Hk). lia. Qed.
Theorem psiO_K : psi (FO (S P) tE) 0 = - (7 * Z.of_nat (S P) + 14).
Proof. rewrite psiO_gen. unfold P. rewrite (kap1_qK ka Hk). lia. Qed.
Theorem cOv_K : lin3m2_ahalf.cOv (S P0) = 0%nat.
Proof. pose proof (cOv_gen P0) as E. rewrite kap1_PbK in E. unfold P0 in *. rewrite (kap1_P0K ka Hk) in E. lia. Qed.
Theorem UoP0_K : lin3d25_window.UoN P0 = 6 * Z.of_N (LpN P0) - 2.
Proof.
  rewrite (UoN_gen P0 ltac:(pose proof P0_ge; lia)). unfold P0. rewrite (kap1_P0K ka Hk), (kap3_P0K ka Hk). lia.
Qed.
Theorem UoP_K : lin3d25_window.UoN P = 6 * Z.of_N (LpN P) - 6.
Proof.
  rewrite (UoN_gen P ltac:(unfold P, PK; lia)). unfold P. rewrite (kap1_K ka Hk), <- kap_kapG, (kap_K ka Hk). lia.
Qed.
Theorem KdP0_K : lin3s6_kd.KdC P0 = 2 * Z.of_N (LpN P0) - 3 * Z.of_nat P0 - 1.
Proof. rewrite (KdC_gen P0 ltac:(pose proof P0_ge; lia)). unfold P0. rewrite (kap1_P0K ka Hk). lia. Qed.
Theorem KdP_K : lin3s6_kd.KdC P = 2 * Z.of_N (LpN P) - 3 * Z.of_nat P + 2.
Proof. rewrite (KdC_gen P ltac:(unfold P, PK; lia)). unfold P. rewrite (kap1_K ka Hk). lia. Qed.
Theorem UK_K : lin3d25_window.UoN P + lin3s6_kd.KdC P = 8 * Z.of_N (LpN P) - 3 * Z.of_nat P - 4.
Proof. rewrite UoP_K, KdP_K. lia. Qed.
Theorem U16_K : U16 P0 = 8 * Z.of_N (LpN P0) - 3 * Z.of_nat P0 + 1.
Proof.
  rewrite U16_fast. unfold U16c. rewrite lin3s9_uo.UoQ_eq, UoP0_K, KdP0_K. lia.
Qed.
Theorem hu_K : 0 <= U16 P0.
Proof. rewrite U16_K. pose proof (LpN_lin P0). lia. Qed.
Theorem Cz_K : Cz P0 = 6 * Z.of_N (LpN P0) - 3 * Z.of_nat P0 - 9.
Proof.
  unfold Cz. rewrite (cO_gen P0 ltac:(pose proof P0_ge; lia)). unfold P0. rewrite (kap3_P0K ka Hk).
  unfold s0N. pose proof (LpN_lin (P0K ka)). lia.
Qed.
Theorem psiPE_K : psi (FE (2 * S P + 2) tE) 0 = - (7 * Z.of_nat (2 * S P + 2) + 8).
Proof.
  replace (2 * S P + 2)%nat with (S (2 * S P + 1)) by lia. rewrite psiE_gen. unfold P. rewrite (kap1_PE1K ka Hk). lia.
Qed.
Theorem cOvPE_K : lin3m2_ahalf.cOv (2 * S P + 2) = 4%nat.
Proof.
  pose proof (cOv_gen (2 * S P + 1)) as E. replace (S (2 * S P + 1)) with (2 * S P + 2)%nat in E by lia.
  unfold P in *. rewrite (kap1_PE1K ka Hk), (kap1_PEK ka Hk) in E. lia.
Qed.
End Kappa.
Theorem U16_gen n : (1 <= n)%nat -> U16 n = 8 * Z.of_N (LpN n) - 2 * Z.of_nat n + 2 - Z.of_N (kapG 3 n).
Proof.
  intro Hn. rewrite U16_fast. unfold U16c. rewrite lin3s9_uo.UoQ_eq, (UoN_gen n Hn), (KdC_gen n Hn). lia.
Qed.
Theorem hu_gen n : (1 <= n)%nat -> 0 <= U16 n.
Proof. intro Hn. rewrite (U16_gen n Hn). pose proof (kapG_le 3 n). pose proof (LpN_lin n). lia. Qed.
Theorem hu16c_gen n : (1 <= n)%nat -> 0 <= U16c n 4.
Proof. intro Hn. rewrite <- U16_fast. exact (hu_gen n Hn). Qed.
