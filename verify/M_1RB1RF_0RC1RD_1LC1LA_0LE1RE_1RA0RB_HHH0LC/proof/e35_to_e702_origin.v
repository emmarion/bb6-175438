(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e12_to_e12_place e1b_to_e1b_sim8 e22_aend_to_aend e29_to_e55_aoff
 e9_to_e16_pi m3_to_s6_dd r2_to_r6_sym r_to_t_count.
From L3 Require lin3e35_kap.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e35_cst.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3e9_unit lin3e9_inv lin3e16_child lin3e16_turn lin3e16_chk
 lin3e21_pass lin3e21_res lin3e30_gen lin3e35_kap.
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
  intro Hn. pose proof (cells0_gen n Hn) as E0. pose proof (cells_sc n Hn) as E1.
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
End lin3e35_cst.

Module lin3e35_hcr.
Import lin3b1_jump lin3s7_blk lin3e9_inv lin3e16_child lin3e16_turn lin3e19_cert lin3e21_res lin3e35_kap lin3e35_cst.
Definition dK (ka : nat) : N := (30 * 2 ^ N.of_nat (PbK ka) + 505 * 4 ^ N.of_nat ka - 16)%N.
Definition crK (ka : nat) : Z := (1020 * 2 ^ Z.of_nat (PbK ka) + 17170 * 4 ^ Z.of_nat ka - 1819)%Z.
Local Open Scope Z_scope.
Lemma dK_Z ka : Z.of_N (dK ka) = 30 * 2 ^ Z.of_nat (PbK ka) + 505 * 4 ^ Z.of_nat ka - 16.
Proof.
  unfold dK.
  rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z. reflexivity.
Qed.
Lemma pow4_L n : 4 ^ Z.of_nat (S n) = 3 * Z.of_N (LpN n) + 1.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite LpN_S.
  replace (Z.of_nat (S (S n))) with (Z.succ (Z.of_nat (S n))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma lK_Z ka : (1 <= ka)%nat -> 4 ^ Z.of_nat ka = 3 * Z.of_N (lK ka) + 1.
Proof. intro H. unfold lK. replace ka with (S (ka - 1)) at 1 by lia. apply pow4_L. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P0 := P0K ka.
Lemma P0_Z : Z.of_nat P0 = 23 * Z.of_N (lK ka) + 4.
Proof. unfold P0, P0K. lia. Qed.
Theorem V0_K : V0 P0 = 6 * Z.of_nat P0 + 14.
Proof. unfold V0. rewrite pow4_L. unfold P0. rewrite (Cz_K ka Hk). lia. Qed.
Theorem c1Z_K kc : c1Z P0 (dK ka) kc =
  20 * 2 ^ Z.of_nat (PbK ka) + 1010 * Z.of_N (lK ka) + 326 - 5 * (2 * Z.of_nat P0 + 2 + kc).
Proof.
  unfold c1Z. rewrite V0_K, dK_Z, (lK_Z ka ltac:(lia)).
  match goal with |- ?a / 3 = ?b => replace a with (b * 3) by lia end. apply Z.div_mul. lia.
Qed.
Theorem hcr_K kc : debc P0 = 4%nat ->
  30 * crK ka = 22185 * (30 * FF P0 - 1) * (17 * c1Z P0 (dK ka) kc)
                - 255 * R30 P0 (c1Z P0 (dK ka) kc) (kpZ P0 kc) kc (debc P0) 0.
Proof.
  intro Hd. rewrite Hd, c1Z_K. unfold R30, KK, L30, PO30, CD15, kpZ. cbv zeta.
  pose proof (psiO_K ka Hk) as EO. pose proof (cQ_K ka Hk) as EQ. unfold PK in EO, EQ. fold P0 in EO, EQ.
  rewrite EO, EQ. unfold P0. rewrite (psiE_K ka Hk), (cOv_K ka Hk), (U16_K ka Hk), uE_zero. fold P0.
  assert (HF : FF P0 = 4 * (3 * Z.of_N (LpN P0) + 1)).
  { unfold FF. replace (Z.of_nat (P0 + 2)) with (Z.succ (Z.of_nat (S P0))) by lia. rewrite Z.pow_succ_r by lia. rewrite pow4_L. reflexivity. }
  rewrite HF. unfold crK. rewrite (lK_Z ka ltac:(lia)).
  replace (Z.of_nat (S (2 * P0 + 2))) with (2 * Z.of_nat P0 + 3) by lia.
  replace (Z.of_nat (S P0)) with (Z.of_nat P0 + 1) by lia.
  rewrite P0_Z. change (Z.of_nat 0) with 0. change (Z.of_nat 4) with 4.
  generalize (2 ^ Z.of_nat (PbK ka)), (Z.of_N (LpN P0)), (Z.of_N (lK ka)). intros W L0 l. ring.
Qed.
Theorem hcr0_K : 0 <= crK ka.
Proof.
  unfold crK. pose proof (Z.pow_nonneg 2 (Z.of_nat (PbK ka)) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)). lia.
Qed.
End Kappa.
End lin3e35_hcr.

Module lin3e35_wok.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_cst lin3e35_hcr.
Local Open Scope N_scope.
Fixpoint altT (t : list ps) (m : nat) : list ps := match m with O => t | S m' => pB :: pD :: altT t m' end.
Lemma altT_len t : forall m, length (altT t m) = (2 * m + length t)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [altT length]. rewrite IH. lia. Qed.
Lemma altT_ne t m : t <> [] -> altT t m <> [].
Proof. destruct m; [auto|discriminate]. Qed.
Lemma altT_rl t : t <> [] -> forall m, removelast (altT t m) = altT (removelast t) m.
Proof.
  intros Ht. induction m as [|m IH]; [reflexivity|]. cbn [altT].
  pose proof (altT_ne t m Ht) as Hne. destruct (altT t m) as [|x v] eqn:E; [contradiction|].
  cbn [removelast]. cbn [removelast] in IH. rewrite <- IH. reflexivity.
Qed.
Lemma altT_app t v : forall m, altT t m ++ v = altT (t ++ v) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [altT app]. rewrite IH. reflexivity. Qed.
Lemma altT_NF t : NF t -> forall m, NF (altT t m).
Proof. intros Ht. induction m as [|m IH]; [exact Ht|]. cbn [altT]. repeat constructor. exact IH. Qed.
Lemma altT_last t : t <> [] -> forall m, lastP (altT t m) = lastP t.
Proof.
  intros Ht. induction m as [|m IH]; [reflexivity|]. cbn [altT].
  rewrite lastP_cons by discriminate. rewrite lastP_cons by (apply altT_ne; exact Ht). exact IH.
Qed.
Lemma altT_Tv t : forall m, 15 * Tv (altT t m) + 32 * 4 ^ N.of_nat (length t) = 15 * Tv t + 32 * 4 ^ N.of_nat (2 * m + length t).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [altT Tv tdg length]. rewrite altT_len.
  replace (N.of_nat (S (S (2 * m + length t)))) with (N.succ (N.succ (N.of_nat (2 * m + length t)))) by lia.
  replace (N.of_nat (2 * S m + length t)) with (N.succ (N.succ (N.of_nat (2 * m + length t)))) by lia.
  rewrite !N.pow_succ_r'. lia.
Qed.
Lemma okS_len : forall w l s, okS w = Some (l, s) -> l = LpN (length w).
Proof.
  induction w as [|x w IH]; intros l s H; [cbn in H; injection H as <- _; reflexivity|].
  cbn [okS] in H. destruct (okS w) as [[l0 s0]|]; [|discriminate]. specialize (IH l0 s0 eq_refl). subst l0.
  cbn [length]. rewrite LpN_S.
  destruct x; try (destruct w; [|discriminate]); try (destruct (1 <=? s0)); try discriminate; injection H as <- _; reflexivity.
Qed.
Lemma okS_alt t l s : okS t = Some (l, s) -> forall m, exists s', okS (altT t m) = Some (LpN (length (altT t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [altT]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [altT okS length]. rewrite E. eexists. split; [rewrite !LpN_S; reflexivity|]. pose proof (LpN_pos (length (altT t m))). lia.
Qed.
Lemma Wok_word P h c om l1 s1 l2 s2 : (1 <= h)%nat -> (h <= P)%nat -> (c mod 4 = 1)%Z ->
  Z.to_N ((AP P - (c - c mod 4)) mod mZ h) = Tv om -> NF om -> length om = h -> lastP om = pD ->
  okS om = Some (l1, s1) -> okS (removelast om ++ [pC; pC]) = Some (l2, s2) ->
  N.of_nat (P - h) <= s1 -> N.of_nat (P - h) <= s2 -> Wok P h c = true.
Proof.
  intros H1 H2 Hc HY Hn Hl Hla E1 E2 Hs1 Hs2. unfold Wok. cbv zeta. rewrite HY, <- Hl, (lowW_Tv om Hn), Hla.
  cbn [outP]. rewrite E1, E2, Tv_mod4, Hl.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Z.eqb_eq _ _) Hc).
  rewrite (proj2 (N.leb_le _ _) Hs1), (proj2 (N.leb_le _ _) Hs2). reflexivity.
Qed.
Lemma Ym_c A Y h : (A mod 4 = 0)%Z -> (Y mod 4 = 0)%Z -> (0 <= Y < mZ h)%Z ->
  (((A + 1 - Y) mod mZ h) mod 4 = 1 /\
   (A - ((A + 1 - Y) mod mZ h - ((A + 1 - Y) mod mZ h) mod 4)) mod mZ h = Y)%Z.
Proof.
  intros HA HY Hb.
  assert (E4 : (((A + 1 - Y) mod mZ h) mod 4 = 1)%Z).
  { rewrite mod_mZ_4. rewrite (Z.div_mod A 4), (Z.div_mod Y 4), HA, HY by lia.
    replace (4 * (A / 4) + 0 + 1 - (4 * (Y / 4) + 0))%Z with (1 + (A / 4 - Y / 4) * 4)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  split; [exact E4|]. rewrite E4.
  replace (A - ((A + 1 - Y) mod mZ h - 1))%Z with (A + 1 - (A + 1 - Y) mod mZ h)%Z by lia.
  rewrite Zminus_mod_idemp_r. replace (A + 1 - (A + 1 - Y))%Z with Y by lia. apply Z.mod_small. exact Hb.
Qed.
Definition hK (ka : nat) : nat := if Nat.odd ka then (ka + 4)%nat else (ka + 5)%nat.
Definition omK (ka : nat) : list ps :=
  if Nat.odd ka then lin3k_phi.pA :: pC :: pD :: altT [pB; pD] (Nat.div2 ka)
  else lin3k_phi.pA :: pD :: lin3k_phi.pA :: altT [pB; pD] (Nat.div2 ka).
Definition clK (ka : nat) : Z := ((AP (PK ka) + 1 - Z.of_N (Tv (omK ka))) mod mZ (hK ka))%Z.
Lemma omK_len ka : length (omK ka) = hK ka.
Proof.
  unfold omK, hK. destruct (Nat.odd ka) eqn:E; cbn [length]; rewrite altT_len; cbn [length].
  - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) by lia.
    rewrite Nat.div2_succ_double. lia.
  - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
    apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double. lia.
Qed.
Lemma omK_NF ka : NF (omK ka).
Proof. unfold omK. destruct (Nat.odd ka); repeat constructor; apply altT_NF; repeat constructor. Qed.
Lemma omK_last ka : lastP (omK ka) = pD.
Proof.
  unfold omK. destruct (Nat.odd ka); repeat (rewrite lastP_cons by (try discriminate; apply altT_ne; discriminate));
    rewrite altT_last by discriminate; reflexivity.
Qed.
Lemma omK_Tv ka : 15 * Tv (omK ka) + 32 = (if Nat.odd ka then 12608 else 49472) * 4 ^ N.of_nat ka.
Proof.
  unfold omK. destruct (Nat.odd ka) eqn:E.
  - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) at 1 by lia.
    rewrite Nat.div2_succ_double. cbn [Tv tdg length]. rewrite altT_len. cbn [length].
    pose proof (altT_Tv [pB; pD] m) as T. cbn [Tv tdg length] in T. change (4 ^ N.of_nat 2) with 16 in T.
    change (4 ^ N.of_nat 1) with 4 in T.
    replace (N.of_nat (S (S (S (2 * m + 2))))) with (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m + 1)))))) by lia.
    replace (N.of_nat (S (S (2 * m + 2)))) with (N.succ (N.succ (N.succ (N.of_nat (2 * m + 1))))) by lia.
    replace (N.of_nat (S (2 * m + 2))) with (N.succ (N.succ (N.of_nat (2 * m + 1)))) by lia.
    replace (N.of_nat (2 * m + 2)) with (N.succ (N.of_nat (2 * m + 1))) in T by lia.
    rewrite !N.pow_succ_r' in *. lia.
  - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
    apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double. cbn [Tv tdg length]. rewrite altT_len. cbn [length].
    pose proof (altT_Tv [pB; pD] m) as T. cbn [Tv tdg length] in T. change (4 ^ N.of_nat 2) with 16 in T.
    change (4 ^ N.of_nat 1) with 4 in T.
    replace (N.of_nat (S (S (S (2 * m + 2))))) with (N.succ (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m))))))) by lia.
    replace (N.of_nat (S (S (2 * m + 2)))) with (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m)))))) by lia.
    replace (N.of_nat (S (2 * m + 2))) with (N.succ (N.succ (N.succ (N.of_nat (2 * m))))) by lia.
    replace (N.of_nat (2 * m + 2)) with (N.succ (N.succ (N.of_nat (2 * m)))) in T by lia.
    rewrite !N.pow_succ_r' in *. lia.
Qed.
Lemma okS_D v l s : okS v = Some (l, s) -> okS (pD :: v) = Some (4 * l + 1, s + 3 * l).
Proof. intro H. cbn [okS]. rewrite H. reflexivity. Qed.
Lemma okS_C v l s : okS v = Some (l, s) -> okS (pC :: v) = Some (4 * l + 1, s + 2 * l).
Proof. intro H. cbn [okS]. rewrite H. reflexivity. Qed.
Lemma okS_A v l s : okS v = Some (l, s) -> 1 <= s -> okS (lin3k_phi.pA :: v) = Some (4 * l + 1, s - 1).
Proof. intros H Hs. cbn [okS]. rewrite H. destruct (N.leb_spec 1 s); [reflexivity|lia]. Qed.
Lemma omK_ok ka t : okS t = Some (LpN (length t), 7 + 25 * N.of_nat (length t - 2)) -> (2 <= length t)%nat -> (2 <= ka)%nat ->
  exists l s, okS (if Nat.odd ka then lin3k_phi.pA :: pC :: pD :: altT t (Nat.div2 ka) else lin3k_phi.pA :: pD :: lin3k_phi.pA :: altT t (Nat.div2 ka)) = Some (l, s) /\
              3 * LpN (S ka) <= s.
Proof.
  intros Ht Hlt Hka. destruct (okS_alt t _ _ Ht (Nat.div2 ka)) as (s0 & E0 & Hs0).
  pose proof (altT_len t (Nat.div2 ka)) as EL. set (L := LpN (length (altT t (Nat.div2 ka)))) in *.
  assert (HL : LpN (S ka) <= (if Nat.odd ka then L else 4 * L + 1)).
  { unfold L. rewrite EL. destruct (Nat.odd ka) eqn:E.
    - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) by lia.
      rewrite Nat.div2_succ_double.
      replace (2 * m + length t)%nat with ((length t - 2) + S (S (2 * m)))%nat by lia.
      generalize (length t - 2)%nat. induction n as [|n IH]; [apply N.le_refl|]. cbn [Nat.add]. rewrite (LpN_S (n + S (S (2 * m)))). lia.
    - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
      apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double.
      replace (2 * m + length t)%nat with ((length t - 2) + S (S (2 * m)))%nat by lia.
      generalize (length t - 2)%nat. induction n as [|n IH]; [cbn [Nat.add]; rewrite !LpN_S; lia|].
      cbn [Nat.add]. rewrite (LpN_S (n + S (S (2 * m)))). lia. }
  destruct (Nat.odd ka).
  - pose proof (okS_D _ _ _ E0) as E1. pose proof (okS_C _ _ _ E1) as E2.
    pose proof (okS_A _ _ _ E2 ltac:(lia)) as E3. eexists _, _. split; [exact E3|]. lia.
  - pose proof (okS_A _ _ _ E0 ltac:(lia)) as E1. pose proof (okS_D _ _ _ E1) as E2.
    pose proof (okS_A _ _ _ E2 ltac:(lia)) as E3. eexists _, _. split; [exact E3|]. lia.
Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let h := hK ka.
Lemma h_bd : (ka + 4 <= h <= ka + 5)%nat.
Proof. unfold h, hK. destruct (Nat.odd ka); lia. Qed.
Lemma P_l : N.of_nat P = 46 * lK ka + 10.
Proof. unfold P, PK, P0K. lia. Qed.
Lemma APmod4 : (AP P mod 4 = 0)%Z.
Proof.
  unfold P. rewrite (AP_K ka Hk). fold P. pose proof P_l as EP.
  assert (EL : exists a, LpN P = 4 * a + 1) by (destruct P as [|p] eqn:E; [lia|]; exists (LpN p); apply LpN_S).
  assert (El : exists b, lK ka = 4 * b + 1).
  { unfold lK. destruct (ka - 1)%nat as [|p] eqn:E; [lia|]. exists (LpN p). apply LpN_S. }
  destruct EL as [a Ea], El as [b Eb]. rewrite Ea.
  replace (6 * Z.of_N (4 * a + 1) - 3 * Z.of_nat P - 10)%Z with ((6 * Z.of_N a - 138 * Z.of_N b - 43) * 4)%Z by lia.
  apply Z.mod_mul. lia.
Qed.
Lemma Y_lt : (0 <= Z.of_N (Tv (omK ka)) < mZ h)%Z.
Proof.
  pose proof (lin3s7_blk.Tv_bnd (omK ka)) as H. rewrite omK_len in H. fold h in H. unfold mZ.
  apply N2Z.inj_le in H. rewrite N2Z.inj_add, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 4) with 4%Z in H. lia.
Qed.
Lemma clK_m4 : (clK ka mod 4 = 1)%Z.
Proof.
  refine (proj1 (Ym_c (AP P) (Z.of_N (Tv (omK ka))) h APmod4 _ Y_lt)).
  pose proof (Tv_mod4 (omK ka)) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_mod in H. exact H.
Qed.
Theorem wok_K : Wok P h (clK ka) = true.
Proof.
  pose proof (omK_ok ka [pB; pD] eq_refl ltac:(cbn; lia) ltac:(lia)) as (l1 & s1 & E1 & Hs1).
  pose proof (omK_ok ka [pB; pC; pC] eq_refl ltac:(cbn; lia) ltac:(lia)) as (l2 & s2 & E2 & Hs2).
  fold (omK ka) in E1.
  assert (HS : N.of_nat (P - h) <= 3 * LpN (S ka)).
  { pose proof P_l as EP. unfold lK in EP. replace (S ka) with (S (S (ka - 1))) by lia. rewrite !LpN_S. lia. }
  apply (Wok_word P h (clK ka) (omK ka) l1 s1 l2 s2).
  - pose proof h_bd. lia.
  - pose proof P_l as EP. pose proof (LpN_lin (ka - 1)) as Hl. unfold lK in EP. pose proof h_bd. lia.
  - exact clK_m4.
  - pose proof (Tv_mod4 (omK ka)) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_mod in H.
    unfold clK. fold P h. rewrite (proj2 (Ym_c (AP P) (Z.of_N (Tv (omK ka))) h APmod4 H Y_lt)). apply N2Z.id.
  - apply omK_NF.
  - apply omK_len.
  - apply omK_last.
  - exact E1.
  - rewrite <- E2. f_equal. unfold omK. destruct (Nat.odd ka).
    + assert (Hne : altT [pB; pD] (Nat.div2 ka) <> []) by (apply altT_ne; discriminate).
      destruct (altT [pB; pD] (Nat.div2 ka)) as [|x v] eqn:E; [contradiction|].
      change (removelast (lin3k_phi.pA :: pC :: pD :: x :: v)) with (lin3k_phi.pA :: pC :: pD :: removelast (x :: v)).
      rewrite <- E, altT_rl by discriminate. cbn [app]. rewrite altT_app. reflexivity.
    + assert (Hne : altT [pB; pD] (Nat.div2 ka) <> []) by (apply altT_ne; discriminate).
      destruct (altT [pB; pD] (Nat.div2 ka)) as [|x v] eqn:E; [contradiction|].
      change (removelast (lin3k_phi.pA :: pD :: lin3k_phi.pA :: x :: v)) with (lin3k_phi.pA :: pD :: lin3k_phi.pA :: removelast (x :: v)).
      rewrite <- E, altT_rl by discriminate. cbn [app]. rewrite altT_app. reflexivity.
  - lia.
  - lia.
Qed.
Lemma pow_divide b x y : (0 <= x <= y)%Z -> (b ^ x | b ^ y)%Z.
Proof. intro H. exists (b ^ (y - x))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma res_core : (mZ h | crK ka + 255 * (AP P + 1 - Z.of_N (Tv (omK ka))))%Z /\
                 (mZ h | 15 * (AP P + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z.
Proof.
  pose proof (omK_Tv ka) as EY. pose proof P_l as EP. pose proof (lK_Z ka ltac:(lia)) as Eu.
  pose proof (pow4_L P) as EQ. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl.
  pose proof h_bd as Hh.
  assert (EM : mZ h = (4 ^ Z.of_nat ka * (if Nat.odd ka then 1024 else 4096))%Z).
  { unfold mZ, h, hK. destruct (Nat.odd ka).
    - replace (Z.of_nat (S (ka + 4))) with (Z.of_nat ka + 5)%Z by lia. rewrite Z.pow_add_r by lia. reflexivity.
    - replace (Z.of_nat (S (ka + 5))) with (Z.of_nat ka + 6)%Z by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (D1 : (mZ h | 2 ^ Z.of_nat (PbK ka))%Z).
  { unfold mZ. change 4%Z with (2 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. apply pow_divide. unfold PbK, P0K. lia. }
  assert (D2 : (mZ h | 4 ^ Z.of_nat (S P))%Z) by (unfold mZ; apply pow_divide; lia).
  assert (EA : AP P = (6 * Z.of_N (LpN P) - 3 * Z.of_nat P - 10)%Z) by (exact (AP_K ka Hk)).
  rewrite EA. unfold crK.
  revert EY EP Eu EQ EM D1 D2. generalize (mZ h), (2 ^ Z.of_nat (PbK ka))%Z, (4 ^ Z.of_nat (S P))%Z, (Z.of_N (LpN P)).
  intros m W Q L EY EP Eu EQ EM D1 D2.
  destruct (Nat.odd ka); apply (f_equal Z.of_N) in EY; rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in EY.
  - split.
    + replace (1020 * W + 17170 * 4 ^ Z.of_nat ka - 1819 + 255 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))))%Z
        with (1020 * W + 510 * Q - 204 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_add_r; apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
    + replace (15 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
        with (30 * Q - 12 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
  - split.
    + replace (1020 * W + 17170 * 4 ^ Z.of_nat ka - 1819 + 255 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))))%Z
        with (1020 * W + 510 * Q - 204 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_add_r; apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
    + replace (15 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
        with (30 * Q - 12 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
Qed.
Theorem res_K : ((crK ka + 255 * clK ka) mod mZ h = 0)%Z.
Proof.
  unfold clK. fold P h. pose proof (mZ_pos h) as Hm.
  rewrite Zplus_mod, Zmult_mod_idemp_r, <- Zplus_mod. apply Z.mod_divide; [lia|]. exact (proj1 res_core).
Qed.
Theorem clK_15 : ((15 * clK ka - 107 + 1010 * 4 ^ Z.of_nat ka) mod mZ h = 0)%Z.
Proof.
  unfold clK. fold P h. pose proof (mZ_pos h) as Hm.
  replace (15 * ((AP P + 1 - Z.of_N (Tv (omK ka))) mod mZ h) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
    with ((- 107 + 1010 * 4 ^ Z.of_nat ka) + 15 * ((AP P + 1 - Z.of_N (Tv (omK ka))) mod mZ h))%Z by lia.
  rewrite Zplus_mod, Zmult_mod_idemp_r, <- Zplus_mod. apply Z.mod_divide; [lia|].
  replace (-107 + 1010 * 4 ^ Z.of_nat ka + 15 * (AP P + 1 - Z.of_N (Tv (omK ka))))%Z
    with (15 * (AP P + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z by lia.
  exact (proj2 res_core).
Qed.
End Kappa.
End lin3e35_wok.

Module lin3e35_mwin.
Import lin3s7_blk lin3r20_jumpc lin3e35_cst.
Local Open Scope N_scope.
Lemma okW_okb w : okW w -> okb w = true.
Proof.
  induction w as [|x v IH]; intro H; [reflexivity|]. destruct H as [H1 H2]. cbn [okb]. rewrite (IH H1).
  destruct x; try reflexivity; try (subst v; reflexivity). apply N.leb_le. exact H2.
Qed.
Lemma okS_okb w l s : okS w = Some (l, s) -> okb w = true.
Proof. intro H. apply okW_okb. exact (proj1 (okS_ok w l s H)). Qed.
End lin3e35_mwin.

Module lin3e35_size.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e26_step lin3e27_merge lin3e35_kap lin3e35_cst
 lin3e35_hcr.
Local Open Scope Z_scope.
Theorem psiO_L1_gen n : psi (FO (S n) tE) (LpN (S n) + 1) = 3 * Z.of_N (LpN (S n)) - 6 * Z.of_nat n - 16 - Z.of_N (kapG 1 n).
Proof.
  unfold psi. pose proof (LpN_pos (S n)) as Hp.
  pose proof (cells_fam (FO (S n) tE) (LpN (S n) + 1) (or_introl eq_refl) ltac:(cbn [maxSN]; lia)) as E.
  unfold hdF, rrF, gB in E. cbn [isOdd levF baseF tlen tc length] in E.
  destruct (N.eqb_spec (LpN (S n) + 1) 0) as [E0|_]; [lia|]. destruct (N.leb_spec (LpN (S n) + 1) (LpN (S n))) as [E1|_]; [lia|].
  replace (LpN (S n) + 1 - LpN (S n) - 1)%N with 0%N in E by lia.
  cbn [blkN N.eqb] in E. cbv zeta in E. cbn [cellsW ccl] in E. unfold kapG. lia.
Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P0 := P0K ka.
Let P := PK ka.
Lemma P_ge : (976 <= P)%nat.
Proof. pose proof (P0_ge ka Hk). unfold P, PK. lia. Qed.
Theorem Cw_K : Cw (S P) true = - 12 * Z.of_N (LpN P) - 3 * Z.of_nat P - 16.
Proof.
  unfold Cw, Kc, offR. cbn [isOdd levF baseF tlen tc length regN N.eqb].
  unfold P. rewrite (psiO_K ka Hk), uE_zero, (cQ_K ka Hk). rewrite LpN_S. lia.
Qed.
Theorem D0_K : 2 * 4 ^ Z.of_nat (S P) - (KR P + Cw (S P) true) + Z.of_N (6 * LpN P - 6) = 12 * Z.of_nat P + 16.
Proof. rewrite Cw_K. unfold P. rewrite (KR_K ka Hk), pow4_L. pose proof (LpN_pos (PK ka)). lia. Qed.
Theorem hhbc_K : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1)
                 + Z.of_nat (cQ (S P)) + 8 * 4 ^ Z.of_nat P < KR P.
Proof.
  rewrite psiO_L1_gen. unfold P. rewrite (psiO_K ka Hk), uE_zero, (cQ_K ka Hk), (kap1_K ka Hk), (KR_K ka Hk). fold P.
  pose proof (pow4_L P) as EQ. rewrite Nat2Z.inj_succ, Z.pow_succ_r in EQ by lia. rewrite LpN_S.
  pose proof (LpN_lin P) as Hl. pose proof P_ge.
  revert EQ. generalize (4 ^ Z.of_nat P). intros A EQ. lia.
Qed.
Theorem hl_K : (1400 <= 2 * LpN P)%N.
Proof. pose proof (LpN_lin P). pose proof P_ge. lia. Qed.
End Kappa.
End lin3e35_size.

Module lin3e485_slack.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_wok.
Local Open Scope N_scope.
Fixpoint loss (w:list ps) : N := match w with
| [] => 0 | lin3k_phi.pA::v => 1+loss v | _::v => loss v end.
Lemma keep_slack w : NF w -> forall t l s, okS t=Some(l,s) -> loss w<=s ->
 exists l' s', okS (w++t)=Some(l',s') /\ s<=s'+loss w.
Proof.
 induction w as [|x w IH]; intros H t l s E B.
 - exists l,s. split;[exact E|lia].
 - inversion H as [|? ? F G];subst.
   assert (D:loss w<=s).
   { destruct x;cbn [loss] in B;lia. }
   destruct (IH G _ _ _ E D) as (v & r & L & U).
   assert (P:1<=v) by (rewrite (okS_len _ _ _ L);apply LpN_pos).
   cbn [app]. destruct x;try discriminate;
    change (okS (w++t)=Some(v,r)) in L;cbn [loss] in *;
    cbn [okS];rewrite L.
   all: try (eexists _,_;split;[reflexivity|lia]).
   rewrite (proj2 (N.leb_le 1 r) ltac:(lia)). eexists _,_;split;[reflexivity|lia].
Qed.
End lin3e485_slack.

Module lin3e702_origin.
Import lin3e27_merge lin3e29_stop.
Local Open Scope Z_scope.
Lemma origin_shift p :
 Cw (S p) false = Cw (S p) true + 4^Z.of_nat (S (S p)).
Proof.
 pose proof (Kc_tf (S p)) as H. unfold Cw.
 rewrite N2Z.inj_pow,nat_N_Z in H. change (Z.of_N 4) with 4 in H. lia.
Qed.
End lin3e702_origin.
