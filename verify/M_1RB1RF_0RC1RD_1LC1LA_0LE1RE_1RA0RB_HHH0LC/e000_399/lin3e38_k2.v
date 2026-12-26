From L3 Require lin3e16_child.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_inv lin3e26_step lin3e27_geo lin3e32_scal lin3e33_lean lin3e34_link lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc lin3e37_lean lin3e38_cyc lin3e38_sz lin3e38_l1c.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section SF.
Variables cr K UKv Av OGt PEt psiE0 cOvv CDv FFc Pcz psiO0 uEcQ ccU Lf : Z.
Hypothesis EFf : FFc = 3 * Lf + 1.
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
    [lia| |rewrite <- Hm; lia].
  rewrite <- Hm.
  replace (c2z ka mod m) with (c2z ka - m * (c2z ka / m)) by lia.
  revert E3X. generalize (kap2K ka), (c2z ka), (c2z ka / m), (267911425 * (255 * (48 * t1 + 8 * t2 - 2 * t3) + 30600 * t4)). unfold lam2.
  intros k c d T E3X. lia.
Qed.
End K.
