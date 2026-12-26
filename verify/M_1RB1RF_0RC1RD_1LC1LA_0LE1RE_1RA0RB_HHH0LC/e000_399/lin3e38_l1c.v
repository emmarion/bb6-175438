From L3 Require lin3e16_child lin3m3_ovf lin3s10_core.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e26_step lin3e27_merge lin3e27_law lin3e30_gen lin3e30_e2c lin3e35_kap lin3e35_cst lin3e35_hcr lin3e35_size lin3e36_deb lin3e37_lean lin3e38_cyc lin3e38_sz lin3e38_lvk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
