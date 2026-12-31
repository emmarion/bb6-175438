(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c3_to_d16_seeds.
From L3 Require Import d18_to_d26_hand.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e29_to_e55_aoff e9_to_e16_pi r2_to_r6_sym r_to_t_count c1_to_s8_bor.
From L3 Require lin3e35_kap lin3e16_child.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e35_cst.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3e9_unit lin3e9_inv lin3e16_child lin3e35_kap.
Lemma kapG_le c n : (kapG c n <= 3 * N.of_nat n)%N.
Proof. unfold kapG. pose proof (lin3s9_fresh.cellsW_le (blkN n (LpN n - c))) as H. rewrite blkN_length in H. exact H. Qed.
Local Open Scope Z_scope.
Lemma cells0_gen n : N.of_nat (cellsFN (FO n t1) 0) = (14 + 6 * N.of_nat n + kapG 1 n)%N.
Proof.
   rewrite (cells_fam (FO n t1) 0 (or_intror eq_refl)).
  unfold hdF, rrF, gB, kapG. cbn [isOdd levF baseF tlen tc length N.eqb]. lia.
Qed.
Theorem Uout_gen n : (1 <= n)%nat ->
  lin3d25_comp.Uout n = 6 * Z.of_N (LpN n) - 4 + Z.of_N (kapG 1 n) - Z.of_N (kapG 3 n).
Proof.
  intro Hn. pose proof (cells0_gen n) as E0. pose proof (cells_sc n Hn) as E1.
  pose proof (kapG_le 3 n) as Hk. pose proof (LpN_lin n) as Hl. rewrite kap_kapG in E1.
  rewrite lin3d25_window.Uout_used. unfold usedFN. rewrite N.sub_diag. unfold scN in E1.
  revert E0 E1. generalize (cellsFN (FO n t1) 0), (cellsFN (FO n t1) (2 * LpN n - 2)). intros a b E0 E1. lia.
Qed.
Lemma SW_gen n : N.of_nat (lin3d14_kappa.SW n) = kapG 1 n.
Proof.
  unfold lin3d14_kappa.SW, kapG. rewrite lin3d14_kappa.dsum_dg, <- blkN_eq, LpN_eq. do 2 f_equal. lia.
Qed.
Lemma pow_L q : 2 ^ Z.of_nat (2 * q + 3) = 6 * Z.of_N (LpN q) + 2.
Proof.
  induction q as [|q IH]; [reflexivity|]. rewrite LpN_S.
  replace (Z.of_nat (2 * S q + 3)) with (Z.of_nat (2 * q + 3) + 2) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma cA_gen n : lin3d25_comp.cA n = 6 * Z.of_nat n + 8 + 3 * Z.of_N (kapG 1 n).
Proof. rewrite lin3d25_window.cA_Tthr. unfold lin3d16_comp.Tthr, lin3d14_kappa.e. pose proof (SW_gen n). lia. Qed.
Theorem Kd_gen n :
  lin3d27_death.Kd n = 2 * Z.of_N (LpN n) - 2 * Z.of_nat n + 2 - Z.of_N (kapG 1 n).
Proof.
  rewrite lin3d25_window.Kd_Tthr. unfold lin3d16_comp.Tthr, lin3d14_kappa.e. pose proof (SW_gen n). lia.
Qed.
(* A fresh register takes 6 L of the toll and the levels below take 2 L; the digit sums of the two cancel. *)
Theorem toll_gen n : (1 <= n)%nat -> lin3d27_death.tollL n = 8 * Z.of_N (LpN n) - 2 * Z.of_nat n - 2 - Z.of_N (kapG 3 n).
Proof. intro Hn. unfold lin3d27_death.tollL. rewrite (Uout_gen n Hn), Kd_gen. lia. Qed.
Theorem cO_gen n : (1 <= n)%nat -> cO n (2 * LpN n - 2) = 6 * Z.of_nat n + 11 + Z.of_N (kapG 3 n).
Proof.
  intro Hn. pose proof (LpN_ge5 n Hn) as H5. unfold cO, phiON, phiVO_hwN, oddhw.
  destruct (N.eqb_spec (2 * LpN n - 2) 0); [lia|]. destruct (N.leb_spec (2 * LpN n - 2) (LpN n)); [lia|].
  cbn [fst snd app]. rewrite rl_enc. cbn [dsum length]. rewrite lin3d14_kappa.dsum_app, length_app, lin3d14_kappa.dg_len', blkN_length. cbn [dsum length].
  replace (2 * LpN n - 2 - LpN n - 1)%N with (LpN n - 3)%N by lia.
  pose proof (lin3d14_kappa.dsum_dg (blkN n (LpN n - 3))) as E. unfold kapG. lia.
Qed.
Theorem psiE_gen n : psi (FE (S n) tE) 0 = - (6 * Z.of_nat n + 16 + Z.of_N (kapG 1 n)).
Proof.
  unfold psi. pose proof (cells_fam (FE (S n) tE) 0 (or_introl eq_refl)) as E.
  unfold hdF, rrF, gB in E. cbn [isOdd levF baseF tlen tc length blkN N.eqb] in E. cbv zeta in E.
  cbn [cellsW ccl] in E. unfold kapG. lia.
Qed.
Theorem psiO_gen n : psi (FO n tE) 0 = - (6 * Z.of_nat n + 13 + Z.of_N (kapG 1 n)).
Proof.
  unfold psi. pose proof (cells_fam (FO n tE) 0 (or_introl eq_refl)) as E.
  unfold hdF, rrF, gB in E. cbn [isOdd levF baseF tlen tc length N.eqb] in E. unfold kapG. lia.
Qed.
Theorem cQ_gen n : (1 <= n)%nat -> Z.of_nat (cQ (S n)) = Z.of_N (kapG 3 n) + 3 - Z.of_N (kapG 2 n).
Proof.
  intro Hn. pose proof (cQ_cells n Hn) as E. pose proof (cells_sc n Hn) as E1. pose proof (cells_sc1 n Hn) as E2.
  unfold kapG. unfold kap in E1. revert E E1 E2.
  generalize (cellsFN (FO n t1) (scN n + 1)), (cellsFN (FO n t1) (scN n)), (cQ (S n)),
    (cellsW (blkN n (LpN n - 3))), (cellsW (blkN n (LpN n - 2))). intros a b c x y E E1 E2. lia.
Qed.
Theorem overflow_kap n T c : roundT (enc (phiE (S n) 0)) T = Some (enc (3 :: dg (blk (S n) (Lp (S n) - 1)) ++ [0])%nat, T, c) ->
  Z.of_nat c + Z.of_N (kapG 1 n) = 2 + Z.of_N (kapG 1 (S n)).
Proof.
  intro HO. apply roundT_cells in HO. rewrite !rl_enc in HO.
  unfold phiE in HO. cbn [dsum length tlen tc] in HO. rewrite !lin3d14_kappa.dsum_app, !length_app, !lin3d14_kappa.dg_len' in HO.
  cbn [dsum length] in HO.
  pose proof (blkN_eq (S n) 0) as B0. pose proof (blkN_eq (S n) (Lp (S n) - 1)) as B1.
  pose proof (LpN_eq (S n)) as EL. pose proof (LpN_pos (S n)) as HLp.
  replace (N.of_nat (Lp (S n) - 1)) with (LpN (S n) - 1)%N in B1 by lia. change (N.of_nat 0) with 0%N in B0.
  rewrite <- B0, <- B1 in HO. rewrite !blkN_length in HO.
  pose proof (lin3d14_kappa.dsum_dg (blkN (S n) 0)) as D0. pose proof (lin3d14_kappa.dsum_dg (blkN (S n) (LpN (S n) - 1))) as D1.
  unfold kapG. set (w1 := blkN (S n) (LpN (S n) - 1)) in *.
  cbn [blkN N.eqb] in D0. cbv zeta in D0. cbn [cellsW ccl] in D0.
  cbn [blkN N.eqb] in HO. cbv zeta in HO. lia.
Qed.
Theorem cOv_gen n : Z.of_nat (lin3m2_ahalf.cOv (S n)) + Z.of_N (kapG 1 n) = 2 + Z.of_N (kapG 1 (S n)).
Proof. exact (overflow_kap n tE _ (proj2 (lin3m2_ahalf.cOv_spec (S n)))). Qed.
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
Lemma P0_ge : (N.to_nat 487 <= P0)%nat.
Proof. pose proof P0_l. pose proof l_ge. lia. Qed.
Theorem kap1_PbK : kapG 1 (S P0) = N.of_nat (S P0).
Proof.
  pose proof P0_l as E. unfold l, lK in E. fold k in E. assert (Hk2 : (2 <= k)%nat) by (unfold k; lia).
  rewrite (proj1 (near_B k 1 (S P0) 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))). lia.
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
Theorem psiO_K : psi (FO (S P) tE) 0 = - (7 * Z.of_nat (S P) + 14).
Proof. rewrite psiO_gen. unfold P. rewrite (kap1_qK ka Hk). lia. Qed.
Theorem UK_K : lin3d27_death.tollL P = 8 * Z.of_N (LpN P) - 3 * Z.of_nat P - 4.
Proof.
  rewrite (toll_gen P ltac:(unfold P, PK; lia)). unfold P. rewrite <- kap_kapG, (kap_K ka Hk). lia.
Qed.
Theorem U16_K : U16 P0 = 8 * Z.of_N (LpN P0) - 3 * Z.of_nat P0 + 1.
Proof.
  unfold U16. rewrite (toll_gen P0 ltac:(pose proof P0_ge; lia)). unfold P0. rewrite (kap3_P0K ka Hk). lia.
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
  intro Hn. unfold U16. rewrite (toll_gen n Hn). lia.
Qed.
End lin3e35_cst.

Module lin3e35_hcr.
Import lin3b1_jump lin3s7_blk lin3e35_kap.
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
Theorem hcr0_K : 0 <= crK ka.
Proof.
  unfold crK. pose proof (Z.pow_nonneg 2 (Z.of_nat (PbK ka)) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)). lia.
Qed.
End Kappa.
End lin3e35_hcr.

Module lin3e35_wok.
Import lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr.
Local Open Scope N_scope.
Lemma pow_divide b x y : (0 <= x <= y)%Z -> (b ^ x | b ^ y)%Z.
Proof. intro H. exists (b ^ (y - x))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Definition hK (ka : nat) : nat := if Nat.odd ka then (ka + 4)%nat else (ka + 5)%nat.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let h := hK ka.
Lemma h_bd : (ka + 4 <= h <= ka + 5)%nat.
Proof. unfold h, hK. destruct (Nat.odd ka); lia. Qed.
Lemma P_l : N.of_nat P = 46 * lK ka + 10.
Proof. unfold P, PK, P0K. lia. Qed.
Lemma P_four : (Z.of_nat P mod 4 = 0)%Z.
Proof.
  pose proof P_l as E. unfold lK in E.
  replace (ka-1)%nat with (S (ka-2)) in E by lia. rewrite LpN_S in E. lia.
Qed.
(* The class of the root: r is the gap in front of a marker, and AP P + 1 - r is what the gap leaves of the price of a fresh register.
   Modulo 4^(h+1) this rest is the number T with 15 T + 32 = 320*4^ka + 12*4^(h+1). *)
Definition atRoot (r : Z) := exists q, (15 * (AP P + 1 - r) + 32 = 320 * 4 ^ Z.of_nat ka + (12 + 15 * q) * mZ h)%Z.
Lemma root_class r : (mZ h | 15 * r - 107 + 1010 * 4 ^ Z.of_nat ka)%Z -> atRoot r.
Proof.
  intros [k E]. pose proof P_l as EP. pose proof (lK_Z ka ltac:(lia)) as Eu. pose proof (pow4_L P) as EQ. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl.
  pose proof h_bd as Hh. pose proof (AP_K ka Hk) as EA. fold P in EA.
  destruct (pow_divide 4 (Z.of_nat (S h)) (Z.of_nat (S P)) ltac:(lia)) as [q D]. fold (mZ h) in D.
  assert (exists a, mZ h = 15 * a + 1)%Z as [a M].
  { exists ((mZ h - 1) / 15)%Z. assert (Ev : exists b, S h = (2 * b)%nat) by (unfold h, hK; pose proof (Nat.div2_odd ka); destruct (Nat.odd ka); cbn [Nat.b2n] in *; [exists (Nat.div2 ka + 3)%nat|exists (Nat.div2 ka + 3)%nat]; lia).
    destruct Ev as [b Ev]. unfold mZ. rewrite Ev, Nat2Z.inj_mul, Z.pow_mul_r by lia. change (4 ^ Z.of_nat 2)%Z with 16%Z.
    clear. induction b as [|b IH]; [reflexivity|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  assert (F : (15 * (AP P + 1 - r) + 32 = 320 * 4 ^ Z.of_nat ka + (30 * q - k) * mZ h)%Z) by lia.
  exists ((30 * q - k - 12) / 15)%Z. rewrite F. f_equal. f_equal. rewrite M in F. lia.
Qed.
End Kappa.
End lin3e35_wok.

Module lin3e35_size.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e27_merge lin3e35_kap lin3e35_cst.
Local Open Scope Z_scope.
Theorem psiO_L1_gen n : psi (FO (S n) tE) (LpN (S n) + 1) = 3 * Z.of_N (LpN (S n)) - 6 * Z.of_nat n - 16 - Z.of_N (kapG 1 n).
Proof.
  unfold psi. pose proof (LpN_pos (S n)) as Hp.
  pose proof (cells_fam (FO (S n) tE) (LpN (S n) + 1) (or_introl eq_refl)) as E.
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
Lemma P_ge : (N.to_nat 976 <= P)%nat.
Proof. pose proof (P0_ge ka Hk). unfold P, PK. lia. Qed.
Theorem Cw_K : Cw (S P) true = - 12 * Z.of_N (LpN P) - 3 * Z.of_nat P - 16.
Proof.
  unfold Cw, Kc, offR. cbn [isOdd levF baseF tlen tc length regN N.eqb].
  unfold P. rewrite (psiO_K ka Hk), (cQ_K ka Hk). rewrite LpN_S. lia.
Qed.
End Kappa.
End lin3e35_size.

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
