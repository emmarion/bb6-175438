(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval e22_aend_to_aend e26_to_e485_digits
 e27_to_e28_merge e29_to_e55_aoff e35_to_e36_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e35_size.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e17_law lin3e17_bval lin3e26_step
 lin3e27_merge lin3e35_kap lin3e35_cst lin3e35_hcr.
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
                 + Z.of_nat (cQ (S P)) + 4 ^ Z.of_nat P - (12 * Z.of_nat P + 16) < KR P.
Proof.
  rewrite psiO_L1_gen. unfold P. rewrite (psiO_K ka Hk), uE_zero, (cQ_K ka Hk), (kap1_K ka Hk), (KR_K ka Hk). fold P.
  pose proof (pow4_L P) as EQ. rewrite Nat2Z.inj_succ, Z.pow_succ_r in EQ by lia. rewrite LpN_S.
  pose proof (LpN_lin P) as Hl. pose proof P_ge.
  revert EQ. generalize (4 ^ Z.of_nat P). intros A EQ. lia.
Qed.
Theorem OG_K : 4096 * (4 ^ Z.of_nat P * 4 ^ Z.of_nat P) - 5000 * 4 ^ Z.of_nat P <= 15 * OGc (S P) (KR P) true.
Proof.
  unfold OGc, CB. rewrite Cw_K. unfold offR. cbn [isOdd levF regN hdd N.eqb].
  replace (S P - 1)%nat with P by lia. unfold P. rewrite (KR_K ka Hk). fold P.
  pose proof (cK_closed P) as EC. pose proof (qK_closed P) as EQk. pose proof (pow4_L P) as EQ. pose proof P_ge as HP.
  pose proof (LpN_lin P) as Hl.
  assert (E2 : 4 * 4 ^ Z.of_nat (2 * S P - 3) = 4 ^ Z.of_nat P * 4 ^ Z.of_nat P).
  { rewrite <- Z.pow_add_r by lia. replace (4 * 4 ^ Z.of_nat (2 * S P - 3)) with (4 ^ 1 * 4 ^ Z.of_nat (2 * S P - 3)) by lia.
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (E16 : 16 ^ Z.of_nat (S P) = 16 * (4 ^ Z.of_nat P * 4 ^ Z.of_nat P)).
  { change 16 with (4 * 4) at 1. rewrite Z.pow_mul_l. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia. ring. }
  rewrite E16 in EC. rewrite LpN_S.
  rewrite !Nat2Z.inj_succ in *. rewrite !Z.pow_succ_r in * by (clear - HP P;lia).
  change (Z.of_nat 0) with 0.
  assert (HA : 4 ^ 976 <= 4 ^ Z.of_nat P) by (apply Z.pow_le_mono_r; (clear - HP P;lia)).
  assert (H976 : 1000000 <= 4 ^ 976) by (vm_compute; discriminate).
  replace (Z.of_N (4 * LpN P + 1 + 1)) with (4 * Z.of_N (LpN P) + 2) by (clear - P;lia).
  assert (HPL : 4 * Z.of_nat P + 1 <= Z.of_N (LpN P)) by (clear - Hl P;lia).
  revert EC EQk EQ E2 HA HPL. generalize (4 ^ Z.of_nat (2 * S P - 3)), (lin3e17_law.cK P), (Z.of_N (lin3e17_law.qK P)), (4 ^ Z.of_nat P), (Z.of_N (LpN P)).
  intros A3 c qk A L EC EQk EQ E2 HA HPL.
  assert (HL : 3 * L = 4 * A - 1) by (clear - EQ;lia).
  assert (HT : 3 * ((32 * A + 1) * (24 * L - 9 * Z.of_nat P - 4 + (-12 * L - 3 * Z.of_nat P - 16)))
               = (32 * A + 1) * (48 * A - 12 - 36 * Z.of_nat P - 60)) by (replace (48 * A - 12) with (36 * L) by lia; ring).
  assert (HX : 3 * ((32 * A + 1) * (24 * L - 9 * Z.of_nat P - 4 + (-12 * L - 3 * Z.of_nat P - 16))) <= 1536 * (A * A) + 48 * A).
  { rewrite HT. replace (1536 * (A * A) + 48 * A) with ((32 * A + 1) * (48 * A)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (HAA : 1000000 * A <= A * A) by (apply Z.mul_le_mono_nonneg_r; (clear - HA;lia)).
  rewrite Z.mul_opp_l. clear HT.
  revert EC E2 HX HAA. generalize ((32 * A + 1) * (24 * L - 9 * Z.of_nat P - 4 + (-12 * L - 3 * Z.of_nat P - 16))), (A * A).
  intros X AA EC E2 HX HAA. lia.
Qed.
Theorem hb2_K : B2 P0 <= OGc (S P) (KR P) true.
Proof.
  pose proof OG_K as H. unfold B2, lin3e26_step.UK. fold P0. change (2 * P0 + 2)%nat with P.
  unfold P at 2 3. rewrite (UK_K ka Hk). fold P. unfold P at 1. rewrite (KR_K ka Hk). fold P.
  pose proof (pow4_L P) as EQ. rewrite Nat2Z.inj_succ, Z.pow_succ_r in EQ by lia. pose proof P_ge as HP.
  assert (HA : 4 ^ 976 <= 4 ^ Z.of_nat P) by (apply Z.pow_le_mono_r; lia).
  assert (H976 : 1000000 <= 4 ^ 976) by (vm_compute; discriminate).
  assert (HPL : 4 * Z.of_nat P + 1 <= Z.of_N (LpN P)) by (pose proof (LpN_lin P); (clear - H0 P;lia)).
  revert H EQ HA HPL. generalize (OGc (S P) (KR P) true), (4 ^ Z.of_nat P), (Z.of_N (LpN P)). intros OG A L H EQ HA HPL.
  assert (HAA : 1000000 * A <= A * A) by (apply Z.mul_le_mono_nonneg_r; (clear - HA;lia)).
  revert H HAA. generalize (A * A). intros AA H HAA. lia.
Qed.
Theorem hl_K : (1400 <= 2 * LpN P)%N.
Proof. pose proof (LpN_lin P). pose proof P_ge. lia. Qed.
End Kappa.
End lin3e35_size.

Module lin3e702_origin.
Import lin3b1_jump lin3e9_unit lin3e35_kap lin3e35_size lin3e27_merge lin3e29_stop lin3e35_wok lin3e35_mwin lin3e28_merge.
Lemma origin_shift p :
 Cw (S p) false = Cw (S p) true + 4^Z.of_nat (S (S p)).
Proof.
 pose proof (Kc_tf (S p)) as H. unfold Cw.
 rewrite N2Z.inj_pow,nat_N_Z in H. change (Z.of_N 4) with 4 in H. lia.
Qed.
End lin3e702_origin.

Module lin3e702_cancel.
Import lin3t_round lin3b1_jump lin3e9_unit lin3r20_jumpc lin3e17_bval lin3e27_merge lin3e22_climb lin3e702_origin.
Lemma jump_credit p : (1<=p)%nat ->
 2048*4^Z.of_nat (2*S p-3)=32*(4^Z.of_nat p*4^Z.of_nat (S (S p))).
Proof.
 intro H. rewrite <-Z.pow_add_r by lia.
 replace (Z.of_nat p+Z.of_nat (S (S p))) with (3+Z.of_nat (2*S p-3)) by lia.
 rewrite Z.pow_add_r by lia. change (4^3) with 64. ring.
Qed.
Theorem same_PE p K : (1<=p)%nat -> PEc (S p) K false = PEc (S p) K true.
Proof.
 intro H. unfold PEc. rewrite origin_shift. replace (S p-1)%nat with p by lia.
 change (Z.of_nat (hdd false)) with 1. change (Z.of_nat (hdd true)) with 0.
 rewrite jump_credit by exact H. ring.
Qed.
Lemma off_cost p :
 3*Z.of_N (offR (FO (S p) t1) (regN true)) -
 3*Z.of_N (offR (FO (S p) t1) (regN false)) + 1 = 4^Z.of_nat (S (S p)).
Proof.
 pose proof (six_LpN (S p)) as E.
 assert (R:Z.of_N (lin3e22_climb.p4 (S (S p)))=4^Z.of_nat (S (S p))) by (rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
 change (3*Z.of_N (LpN (S p)+1) - 3*1 + 1 = 4^Z.of_nat (S (S p))). lia.
Qed.
Theorem same_OG p K : (1<=p)%nat -> OGc (S p) K false = OGc (S p) K true.
Proof.
 intro H. unfold OGc, CB. rewrite origin_shift. replace (S p-1)%nat with p by lia.
 change (Z.of_nat (hdd false)) with 1. change (Z.of_nat (hdd true)) with 0.
 rewrite jump_credit by exact H. pose proof (off_cost p) as E. replace (4^Z.of_nat (S (S p))) with (3*Z.of_N (offR (FO (S p) t1) (regN true)) - 3*Z.of_N (offR (FO (S p) t1) (regN false)) + 1) by exact E. ring.
Qed.
End lin3e702_cancel.
