From L3 Require lin3d25_window lin3m2_ahalf lin3m3_ovf lin3s10_core lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e32_scal lin3e33_lean lin3e34_link lin3e35_kap lin3e35_hcr lin3e37_winc lin3e37_lean lin3e38_cyc lin3e38_sz lin3e38_k2 lin3e38_lvl lin3e39_link lin3e39_sz lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section L1.
Variables cr K UKv Av OGt PEt psiE0 cOvv CDv FFc Pcz psiO0 uEcQ ccU Lf : Z.
Lemma l1_kap : kapN 256 cr K UKv OGt PEt psiE0 cOvv Pcz psiO0 uEcQ ccU Lf = kap2a cr K UKv OGt PEt psiE0 cOvv Pcz psiO0 uEcQ ccU Lf.
Proof.
  unfold kapN, kap2a, SFG, SFa, tauG, tauF, T4G, T4, rdG, rdF, rcG, rcF, rbG, rbF, scG, reG, lamNext, lam2, muL. rewrite !reOf_val. ring.
Qed.
End L1.
Notation kapNL lam kap n :=
  (kapN lam kap (KR n) (lin3d25_window.UoN n + lin3s6_kd.KdC n) (OGc (S n) (KR n) true) (PEc (S n) (KR n) true)
       (psi (FE (2 * S n + 2) tE) 0) (Z.of_nat (lin3m2_ahalf.cOv (2 * S n + 2))) (Z.of_nat (2 * n + 3))
       (psi (FO (2 * (2 * n + 3) + 3) tE) 0)
       (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * n + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * n + 3) + 3)))
       (Z.of_nat (debc (2 * n + 3)) + U16' n) (Z.of_N (LpN (2 * n + 4)))).
Definition kapLv (lam kap : Z) (n : nat) : Z := kapNL lam kap n.
Lemma kapLv_unf lam kap n : kapLv lam kap n = kapNL lam kap n.
Proof. reflexivity. Qed.
Theorem kapLv_form lam kap n c' :
  kapLv lam kap n + (lamNext lam - 1) * c' = (4 * lam + 1) * (lam * muL lam + 1) * ((lam - 1) * (c' - 4 - CONL n) + 10 * kap).
Proof. unfold kapLv, CONL. apply kap_formG. Qed.
Theorem res_nextL lam kap n m c : 0 < m -> (kap + (lam - 1) * c) mod m = 0 ->
  (kapLv lam kap n + (lamNext lam - 1) * (4 + CONL n + 10 * c)) mod m = 0.
Proof. unfold kapLv, CONL. apply res_nextG. Qed.
Theorem kap2K_G ka : kap2K ka = kapLv 256 (crK ka) (PK ka).
Proof. unfold kap2K, kapLv. rewrite l1_kap, lin3s10_core.cOvNC_eq, lin3m3_ovf.cOvN_eq. reflexivity. Qed.
Lemma pow4_div (x y : nat) : (x <= y)%nat -> exists t, 4 ^ Z.of_nat y = t * 4 ^ Z.of_nat x.
Proof. intro H. exists (4 ^ (Z.of_nat y - Z.of_nat x)). rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Definition c3z (ka : nat) : Z := - (2869 * 4 ^ Z.of_nat ka + Z.of_N (lK ka) + 300).
Section K.
Variables ka j : nat.
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hj : (2 * S j <= PbK ka)%nat.
Let P := PK ka.
Let m := mZ j.
Let Hm : m = 4 ^ Z.of_nat (S j). Proof. reflexivity. Qed.
Let Hm0 : 0 < m. Proof. apply mZ_pos. Qed.
Let HjP : (S j <= S P)%nat. Proof. unfold P, PK, PbK in *. lia. Qed.
Theorem hres2_J : (kap2K ka + (lam2 - 1) * c2z ka) mod m = 0.
Proof.
  pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka) (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka)
                (c2z ka)) as EF.
  fold (kap2K ka) in EF. pose proof (CON_K ka Hk) as EC. pose proof (P_u ka Hk) as EP. pose proof (lK_Z ka ltac:(lia)) as El.
  subst P.
  destruct (pow4_div (S j) (S (PK ka)) HjP) as [t1 E1].
  destruct (pow4_div (S j) (S (2 * PK ka + 3)) ltac:(lia)) as [t2 E2].
  destruct (pow4_div (S j) (S (2 * PK ka + 4)) ltac:(lia)) as [t3 E3].
  assert (E4 : exists t4, 2 ^ Z.of_nat (PbK ka) = t4 * m).
  { exists (2 ^ (Z.of_nat (PbK ka) - 2 * Z.of_nat (S j))). rewrite Hm.
    replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  destruct E4 as [t4 E4]. rewrite <- Hm in E1, E2, E3.
  assert (E3X : 3 * (kap2K ka + (lam2 - 1) * c2z ka - 0) = m * (267911425 * (255 * (48 * t1 + 8 * t2 - 2 * t3) + 30600 * t4))).
  { rewrite Z.sub_0_r, EF. unfold c2z, crK.
    revert EC EP El E1 E2 E3 E4.
    generalize (CONK ka), (4 ^ Z.of_nat (S (PK ka))), (4 ^ Z.of_nat (S (2 * PK ka + 3))), (4 ^ Z.of_nat (S (2 * PK ka + 4))), (2 ^ Z.of_nat (PbK ka)),
      (4 ^ Z.of_nat ka), (Z.of_N (lK ka)), (Z.of_nat (PK ka)).
    intros CN Q Qc Qf W u l p EC EP El E1 E2 E3 E4. subst Q Qc Qf W. lia. }
  rewrite Hm in E3X |- *. apply (mod3 (Z.of_nat (S j)) _ 0 _ ltac:(lia) E3X).
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S j)) ltac:(lia) ltac:(lia)). lia.
Qed.
End K.
Fixpoint lamT (i : nat) : Z := match i with O => lam2 | S i' => lamNext (lamT i') end.
Fixpoint kapT (ka i : nat) : Z := match i with O => kap2K ka | S i' => kapLv (lamT i') (kapT ka i') (PL ka (S i')) end.
Fixpoint cT (ka i : nat) : Z := match i with O => c2z ka | S i' => 4 + CONL (PL ka (S i')) + 10 * cT ka i' end.
Definition lam3 : Z := lamT 1.
Definition kap3K (ka : nat) : Z := kapT ka 1.
Lemma lam3_eq : lam3 = lamNext lam2. Proof. reflexivity. Qed.
Lemma kap3K_eq ka : kap3K ka = kapLv lam2 (kap2K ka) (Pnx (PK ka)). Proof. reflexivity. Qed.
Theorem res_tower ka j i : (3 <= ka)%nat -> (2 * S j <= PbK ka)%nat -> (kapT ka i + (lamT i - 1) * cT ka i) mod mZ j = 0.
Proof.
  intros Hk Hj. induction i as [|i IH]; [exact (hres2_J ka j Hk Hj)|].
  cbn [kapT lamT cT]. apply res_nextL; [apply mZ_pos|exact IH].
Qed.
Section K3.
Variables ka j : nat.
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hj : (2 * S j <= PbK ka)%nat.
Let P2 := PL ka 1.
Let HjP : (S j <= S (PK ka))%nat. Proof. unfold PK, PbK in *. lia. Qed.
Lemma P2_u : 3 * Z.of_nat P2 = 184 * 4 ^ Z.of_nat ka - 40.
Proof. pose proof (P_u ka Hk) as E. unfold P2. cbn [PL]. unfold Pnx. lia. Qed.
Theorem c3_form : exists t, cT ka 1 = c3z ka + mZ j * t.
Proof.
  pose proof (CON_PL ka 1 Hk) as EC. fold P2 in EC. pose proof P2_u as EP. pose proof (lK_Z ka ltac:(lia)) as El.
  assert (HP2 : (S j <= S P2)%nat) by (unfold P2; cbn [PL]; unfold Pnx; lia).
  destruct (pow4_div (S j) (S P2) HP2) as [t1 E1].
  destruct (pow4_div (S j) (S (2 * P2 + 3)) ltac:(lia)) as [t2 E2].
  destruct (pow4_div (S j) (S (2 * P2 + 4)) ltac:(lia)) as [t3 E3].
  change (4 ^ Z.of_nat (S j)) with (mZ j) in E1, E2, E3.
  assert (E3X : 3 * (cT ka 1 - c3z ka - 0) = 4 ^ Z.of_nat (S j) * (- 48 * t1 - 8 * t2 + 2 * t3)).
  { change (4 ^ Z.of_nat (S j)) with (mZ j). cbn [cT]. fold P2. unfold c3z, c2z.
    revert EC EP El E1 E2 E3.
    generalize (CONL P2), (4 ^ Z.of_nat (S P2)), (4 ^ Z.of_nat (S (2 * P2 + 3))), (4 ^ Z.of_nat (S (2 * P2 + 4))),
      (4 ^ Z.of_nat ka), (Z.of_N (lK ka)), (Z.of_nat P2), (mZ j).
    intros CN Q Qc Qf u l p mm EC EP El E1 E2 E3. subst Q Qc Qf. lia. }
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S j)) ltac:(lia) ltac:(lia)) as Hp.
  pose proof (mod3 (Z.of_nat (S j)) _ 0 _ ltac:(lia) E3X ltac:(lia)) as HM.
  apply Z.mod_divide in HM; [|lia]. destruct HM as [t Ht]. exists t. unfold mZ. lia.
Qed.
Theorem hres3_K : (kap3K ka + (lam3 - 1) * c3z ka) mod mZ j = 0.
Proof.
  assert (H : (kap3K ka + (lam3 - 1) * cT ka 1) mod mZ j = 0) by exact (res_tower ka j 1 Hk Hj).
  destruct c3_form as [t Ht]. rewrite Ht in H. revert H. generalize (kap3K ka), lam3, (c3z ka), (mZ j). clear.
  intros k l c mm H.
  replace (k + (l - 1) * (c + mm * t)) with (k + (l - 1) * c + ((l - 1) * t) * mm) in H by ring.
  rewrite Z_mod_plus_full in H. exact H.
Qed.
Definition c3K : Z := c3z ka mod mZ j.
Theorem hres3_c : (kap3K ka + (lam3 - 1) * c3K) mod mZ j = 0.
Proof.
  pose proof hres3_K as H. unfold c3K. pose proof (mZ_pos j) as Hm.
  revert H Hm. generalize (kap3K ka), lam3, (c3z ka), (mZ j). clear. intros k l c mm H Hm.
  pose proof (Z.div_mod c mm ltac:(lia)) as D.
  replace (c mod mm) with (c - mm * (c / mm)) by lia.
  replace (k + (l - 1) * (c - mm * (c / mm))) with (k + (l - 1) * c + (- (l - 1) * (c / mm)) * mm) by ring.
  rewrite Z_mod_plus_full. exact H.
Qed.
End K3.
Definition yT (ka i : nat) : Z := AP (PL ka (S i)) - (cT ka i - 3).
Lemma PL_mod4 ka i : exists t, Z.of_nat (PL ka (S i)) = 4 * t.
Proof. exists (Z.of_nat (PL ka i) + 2). cbn [PL]. unfold Pnx. lia. Qed.
Section Land.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Lemma lK_odd : exists t, Z.of_N (lK ka) = 4 * t + 1.
Proof. exists (Z.of_N (LpN (ka - 2))). unfold lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia. Qed.
Theorem cT_mod4 i : cT ka i mod 4 = 3.
Proof.
  induction i as [|i IH].
  - cbn [cT]. unfold c2z. destruct lK_odd as [t Ht]. rewrite Ht.
    replace (Z.of_nat ka) with (1 + Z.of_nat (ka - 1)) by lia. rewrite Z.pow_add_r by lia.
    replace (- (397 * (4 ^ 1 * 4 ^ Z.of_nat (ka - 1)) + (4 * t + 1) + 8)) with (3 + (- 397 * 4 ^ Z.of_nat (ka - 1) - t - 3) * 4) by ring.
    rewrite Z_mod_plus_full. reflexivity.
  - cbn [cT]. pose proof (CON_PL ka (S i) Hk) as EC. destruct (PL_mod4 ka i) as [t Ht]. rewrite Ht in EC.
    destruct (pow4_div 1 (S (PL ka (S i))) ltac:(lia)) as [t1 E1].
    destruct (pow4_div 1 (S (2 * PL ka (S i) + 3)) ltac:(lia)) as [t2 E2].
    destruct (pow4_div 1 (S (2 * PL ka (S i) + 4)) ltac:(lia)) as [t3 E3].
    change (4 ^ Z.of_nat 1) with 4 in E1, E2, E3. rewrite E1, E2, E3 in EC.
    pose proof (Z.div_mod (cT ka i) 4 ltac:(lia)) as D. rewrite IH in D.
    assert (E : 3 * (4 + CONL (PL ka (S i)) + 10 * cT ka i - 3) = 4 ^ 1 * (54 * t + 12 - 48 * t1 - 8 * t2 + 2 * t3 + 30 * (cT ka i / 4) + 21))
      by (change (4 ^ 1) with 4; revert EC D; generalize (CONL (PL ka (S i))), (cT ka i), (cT ka i / 4); intros; lia).
    exact (mod3 1 _ 3 _ ltac:(lia) E ltac:(change (4 ^ 1) with 4; lia)).
Qed.
Theorem yT_next i : exists t, yT ka (S i) = 10 * yT ka i + 40 + 4 ^ Z.of_nat (S (PL ka (S i))) * t.
Proof.
  unfold yT. cbn [cT]. change (PL ka (S (S i))) with (Pnx (PL ka (S i))).
  exact (land_next_R (PL ka (S i)) (regPL ka (S i) Hk) (chPL ka (S i) Hk) (regPL ka (S (S i)) Hk) (cT ka i)).
Qed.
Theorem land3_c3z : AP (PL ka 2) - (c3z ka - 3) = 2 * 4 ^ Z.of_nat (S (PL ka 2)) + 1280 * (5 * Z.of_N (lK ka) + 2).
Proof.
  rewrite (AP_R _ (regPL ka 2 Hk)). unfold c3z. pose proof (pow4_L (PL ka 2)) as EL.
  pose proof (P_u ka Hk) as EP. pose proof (lK_Z ka ltac:(lia)) as El.
  assert (EP3 : Z.of_nat (PL ka 2) = 16 * Z.of_nat (PK ka) + 40) by (cbn [PL]; unfold Pnx; lia).
  revert EL EP El EP3. generalize (Z.of_N (LpN (PL ka 2))), (Z.of_nat (PL ka 2)), (4 ^ Z.of_nat (S (PL ka 2))), (4 ^ Z.of_nat ka), (Z.of_N (lK ka)), (Z.of_nat (PK ka)).
  intros L p3 Q u l p EL EP El EP3. lia.
Qed.
End Land.
Lemma res_modc k l c mm : 0 < mm -> (k + (l - 1) * c) mod mm = 0 -> (k + (l - 1) * (c mod mm)) mod mm = 0.
Proof.
  intros Hm H. pose proof (Z.div_mod c mm ltac:(lia)) as D.
  replace (c mod mm) with (c - mm * (c / mm)) by lia.
  replace (k + (l - 1) * (c - mm * (c / mm))) with (k + (l - 1) * c + (- (l - 1) * (c / mm)) * mm) by ring.
  rewrite Z_mod_plus_full. exact H.
Qed.
Lemma res_auto mm l k c r : 0 < mm -> (mm | l) -> (k + (l - 1) * c) mod mm = 0 -> (l * r + k) mod mm = c mod mm.
Proof.
  intros Hm [t Ht] H. apply Z.mod_divide in H; [|lia]. destruct H as [s Hs].
  replace (l * r + k) with (c + (t * r - t * c + s) * mm) by (subst l; lia). apply Z_mod_plus_full.
Qed.
Lemma lam3_div16 : (4 ^ 16 | lam3).
Proof. exists (lam3 / 4 ^ 16). vm_compute. reflexivity. Qed.
Theorem class3_auto ka j r : (3 <= ka)%nat -> (2 * S j <= PbK ka)%nat -> (j <= 15)%nat -> (lam3 * r + kap3K ka) mod mZ j = c3K ka j.
Proof.
  intros Hk Hj Hj15. unfold c3K. apply res_auto; [apply mZ_pos| |exact (hres3_K ka j Hk Hj)].
  destruct lam3_div16 as [t Ht]. unfold mZ. exists (t * 4 ^ (16 - Z.of_nat (S j))).
  rewrite Ht. rewrite <- Z.mul_assoc. f_equal. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
