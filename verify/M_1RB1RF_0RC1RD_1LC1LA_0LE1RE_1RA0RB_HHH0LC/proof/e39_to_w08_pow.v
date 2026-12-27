(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d27_to_e65_tail d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval
 e12_to_e40_clsx e16_to_e16_chk e17_to_e19_step e17_to_f74_low e22_aend_to_aend e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall
 e29_to_e55_aoff e30_to_e40_chk e33_to_e115_p10 e33_to_e36_yz e35_to_e36_word e38_to_e772_index e39_to_e365_tight e39_to_e523_paid e774_to_e775_short
 m1_to_m2_reent.
From L3 Require lin3e40_reg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e39_inst.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e32_scal
 lin3e33_lean lin3e34_link lin3e35_kap lin3e35_hcr lin3e37_winc lin3e37_lean lin3e38_cyc lin3e38_sz lin3e38_k2 lin3e38_lvl lin3e39_link lin3e39_sz
 lin3s7_blk Znumtheory.
Local Open Scope Z_scope.
Section L1.
Variables cr K UKv OGt PEt psiE0 cOvv Pcz psiO0 uEcQ ccU Lf : Z.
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
End lin3e39_inst.

Module lin3e42_fast.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr lin3e17_law lin3e38_k2
 lin3e39_sz lin3e39_inst lin3e38_sz lin3e38_lvl.
Local Open Scope Z_scope.
Definition Lz (n : nat) : Z := Z.of_N (LpN n).
Definition KRf (n : nat) : Z := 24 * Lz n - 9 * Z.of_nat n - 4.
Definition UKf (n : nat) : Z := 8 * Lz n - 3 * Z.of_nat n - 4.
Definition Cwf (n : nat) : Z := - 12 * Lz n - 3 * Z.of_nat n - 16.
Definition cKf (n : nat) : Z := (8 * 16 ^ Z.of_nat (S n) - 30 * 4 ^ Z.of_nat (S n) - 8) / 15.
Definition PEf (n : nat) : Z :=
  - 32 * (4 ^ Z.of_nat n * (KRf n + Cwf n) - cKf n) + 2048 * 4 ^ Z.of_nat (2 * S n - 3) + 12 - 4 * Z.of_nat (2 * S n + 2) - 8.
Definition OGf (n : nat) : Z := PEf n + (8 * Lz n + 11 * Z.of_nat n + 42).
Definition psiE0f (n : nat) : Z := - (14 * Z.of_nat n + 36).
Definition ccUf (n : nat) : Z := 8 * Lz (2 * n + 3) - 6 * Z.of_nat n - 4.
Definition MRf (n : nat) (M : Z) : Z := 128 * 4 ^ Z.of_nat n * M + PEf n - psiE0f n + 4.
Definition CONLf (n : nat) : Z :=
  (54 * Z.of_nat n + 39 - 48 * 4 ^ Z.of_nat (S n) - 8 * 4 ^ Z.of_nat (S (2 * n + 3)) + 2 * 4 ^ Z.of_nat (S (2 * n + 4))) / 3.
Lemma cKf_eq n : cKf n = lin3e17_law.cK n.
Proof. unfold cKf. rewrite <- (lin3e17_law.cK_closed n). rewrite Z.mul_comm. apply Z.div_mul. lia. Qed.
Definition RegA (n : nat) : Prop := RegSz n /\ ChSz n /\ RegSz (Pnx n).
Lemma regA_PL ka i : (3 <= ka)%nat -> RegA (PL ka i).
Proof. intro Hk. split; [exact (regPL ka i Hk)|]. split; [exact (chPL ka i Hk)|exact (regPL ka (S i) Hk)]. Qed.
Section Cst.
Variable n : nat.
Hypothesis HA : RegA n.
Let HR : RegSz n := proj1 HA.
Let HC : ChSz n := proj1 (proj2 HA).
Let HR2 : RegSz (Pnx n) := proj2 (proj2 HA).
Lemma KRf_eq : KRf n = KR n. Proof. symmetry. exact (KR_R n HR). Qed.
Lemma UKf_eq : UKf n = lin3d25_window.UoN n + lin3s6_kd.KdC n. Proof. symmetry. exact (UK_R n HR). Qed.
Lemma PEf_eq : PEf n = PEc (S n) (KR n) true.
Proof.
  unfold PEf, PEc. rewrite (Cw_R n HR), <- KRf_eq, cKf_eq. cbn [hdd]. replace (S n - 1)%nat with n by lia.
  unfold Cwf, Lz. change (Z.of_nat 0) with 0. ring.
Qed.
Lemma OGf_eq : OGf n = OGc (S n) (KR n) true.
Proof. unfold OGf. rewrite PEf_eq. pose proof (OGPE_R n HR) as E. unfold Lz. lia. Qed.
Lemma psiE0f_eq : psiE0f n = psi (FE (2 * S n + 2) tE) 0. Proof. symmetry. exact (psiE0_R n HR HC). Qed.
Lemma cOv4_eq : 4 = Z.of_nat (lin3m2_ahalf.cOv (2 * S n + 2)). Proof. rewrite (cOv_R n HR HC). reflexivity. Qed.
Lemma ccUf_eq : ccUf n = Z.of_nat (debc (2 * n + 3)) + U16' n. Proof. symmetry. exact (ccU_R n HR HC). Qed.
Lemma MRf_eq M : MRf n M = MRof n M.
Proof. unfold MRf, MRof. rewrite PEf_eq, psiE0f_eq, <- cOv4_eq. reflexivity. Qed.
Lemma CONLf_eq : CONLf n = CONL n.
Proof. unfold CONLf. rewrite <- (CON_R n HR HC HR2). rewrite Z.mul_comm. apply Z.div_mul. lia. Qed.
End Cst.
Fixpoint cTf (ka i : nat) : Z := match i with O => c2z ka | S i' => 4 + CONLf (PL ka (S i')) + 10 * cTf ka i' end.
Lemma cTf_eq ka i : (3 <= ka)%nat -> cTf ka i = cT ka i.
Proof.
  intro Hk. induction i as [|i IH]; [reflexivity|].
  cbn [cTf cT]. rewrite IH, (CONLf_eq (PL ka (S i)) (regA_PL ka (S i) Hk)). reflexivity.
Qed.
End lin3e42_fast.

Module lin3e42_e3.
Import lin3b1_jump lin3e34_tr lin3e17_law lin3e38_sz lin3e42_fast.
Local Open Scope Z_scope.
Lemma E2n n : (2 <= n)%nat -> 4 * 4 ^ Z.of_nat (2 * S n - 3) = 4 ^ Z.of_nat n * 4 ^ Z.of_nat n.
Proof.
  intro Hn. rewrite <- Z.pow_add_r by lia. replace (4 * 4 ^ Z.of_nat (2 * S n - 3)) with (4 ^ 1 * 4 ^ Z.of_nat (2 * S n - 3)) by lia.
  rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma E16n n : 16 ^ Z.of_nat (S n) = 16 * (4 ^ Z.of_nat n * 4 ^ Z.of_nat n).
Proof. change 16 with (4 * 4) at 1. rewrite Z.pow_mul_l. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia. ring. Qed.
Theorem pos_room n M g : RegA n -> 4 * M <= 4 ^ Z.of_nat n -> 1024 * (4 ^ Z.of_nat n * 4 ^ Z.of_nat n) <= Z.of_N g -> MRof n M + 4 <= Z.of_N g.
Proof.
  intros HA HM Hg. rewrite <- (MRf_eq n HA). unfold MRf, PEf, psiE0f, KRf, Cwf, Lz. rewrite cKf_eq.
  pose proof (proj1 HA) as HR. pose proof (proj1 HR) as Hn.
  pose proof (lin3e17_law.cK_closed n) as EC. rewrite E16n in EC.
  pose proof (E2n n ltac:(lia)) as E2. pose proof (L_A n HR) as EL. pose proof (n_A n HR) as HnA. pose proof (A_big n HR) as HAb.
  rewrite !Nat2Z.inj_succ in *. rewrite !Z.pow_succ_r in EC by lia.
  assert (HN : 0 <= Z.of_nat n) by lia.
  replace (Z.of_nat (2 * S n + 2)) with (2 * Z.of_nat n + 4) by lia.
  revert EC E2 EL HnA HAb HM Hg HN.
  generalize (4 ^ Z.of_nat (2 * S n - 3)), (lin3e17_law.cK n), (4 ^ Z.of_nat n), (Z.of_N (LpN n)), (Z.of_N g). generalize (Z.of_nat n). clear.
  intros N E c A L G EC E2 EL HnA HAb HM Hg HN.
  assert (HA0 : 0 <= A) by lia.
  assert (HAL : 3 * (A * L) = 4 * (A * A) - A).
  { replace (3 * (A * L)) with (A * (3 * L)) by ring. rewrite EL. ring. }
  assert (HAN : 12 * (A * N) + 4 * A <= 4 * (A * A)).
  { pose proof (Z.mul_le_mono_nonneg_l (12 * N + 4) (4 * A) A HA0 HnA) as H. replace (A * (12 * N + 4)) with (12 * (A * N) + 4 * A) in H by ring.
    replace (A * (4 * A)) with (4 * (A * A)) in H by ring. exact H. }
  assert (HAN0 : 0 <= A * N) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HAM : 4 * (A * M) <= A * A).
  { pose proof (Z.mul_le_mono_nonneg_l (4 * M) A A HA0 HM) as H. replace (A * (4 * M)) with (4 * (A * M)) in H by ring. exact H. }
  replace (128 * A * M) with (128 * (A * M)) by ring.
  replace (A * (24 * L - 9 * N - 4 + (-12 * L - 3 * N - 16))) with (12 * (A * L) - 12 * (A * N) - 20 * A) by ring.
  revert EC E2 HAL HAN HAN0 HAM Hg HAb. generalize (A * A), (A * L), (A * N), (A * M). intros AA AL AN AM EC E2 HAL HAN HAN0 HAM Hg HAb. lia.
Qed.
End lin3e42_e3.

Module lin3e40_w3.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok
 lin3e35_mwin lin3e36_word lin3e37_winc lin3e38_sz lin3e38_k2 lin3e38_lvl lin3e38_win lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_inst.
Local Open Scope N_scope.
Lemma okGS_len w l s : okGS w = Some (l, s) -> l = LpN (length w).
Proof. intro H. exact (proj1 (proj2 (proj2 (okGS_ok w l s H)))). Qed.
Lemma okGS_repC t l s : okGS t = Some (l, s) -> forall m, exists s', okGS (rep pC t m) = Some (LpN (length (rep pC t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [rep]. rewrite Ht, (okGS_len t l s Ht). split; [reflexivity|lia].
  - cbn [rep okGS length]. rewrite E. cbn [okG1]. eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma okGS_D v l s : okGS v = Some (l, s) -> okGS (pD :: v) = Some (4 * l + 1, s + 3 * l).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
Lemma okGS_B v l s : okGS v = Some (l, s) -> okGS (pB :: v) = Some (4 * l + 1, s + l - 1).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
Lemma pseq_refl a : pseq a a = true.
Proof. induction a as [|x a IH]; [reflexivity|]. cbn [pseq]. rewrite IH. destruct x; reflexivity. Qed.
Lemma WokG_word cl P h c u l1 s1 l2 s2 : (h <= P)%nat -> (c mod 4 = Z.of_N (ub cl))%Z ->
  Z.to_N ((AP P + uD cl - (c - c mod 4)) mod mZ h) = Tv (u ++ map unfz (uvi cl)) -> NF (u ++ map unfz (uvi cl)) ->
  length (u ++ map unfz (uvi cl)) = h ->
  okGS (u ++ uvi cl) = Some (l1, s1) -> okGS (u ++ uvo cl) = Some (l2, s2) -> N.of_nat (P - h) <= s1 -> N.of_nat (P - h) <= s2 ->
  WokG (AP P) cl P h c = true.
Proof.
  intros H2 Hc HY Hn Hl E1 E2 Hs1 Hs2. unfold WokG. cbv zeta. rewrite HY, <- Hl, (lowW_Tv _ Hn), Tv_mod4.
  assert (Ek : (length (u ++ map unfz (uvi cl)) - length (uvi cl))%nat = length u).
  { rewrite length_app, length_map. clear;lia. }
  rewrite Ek, firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r.
  rewrite skipn_app, Nat.sub_diag, skipn_all, skipn_O. cbn [app]. rewrite pseq_refl, E1, E2, Hl.
  rewrite (proj2 (Nat.leb_le _ _) H2), (proj2 (Z.eqb_eq _ _) Hc).
  rewrite (proj2 (N.leb_le _ _) Hs1), (proj2 (N.leb_le _ _) Hs2). reflexivity.
Qed.
Definition uL3 (k : nat) : list ps := pD :: pD :: pB :: pD :: rep pC [] k.
Definition wxL3 (k : nat) : list ps := pD :: pD :: pB :: pD :: rep pC [lin3k_phi.pA; pD; pD; pC; pC] k.
Definition w4L3 (k : nat) : list ps := pD :: pB :: pD :: rep pC [lin3k_phi.pA; pD; pD; pC; pC; pD] k.
Section Words3.
Variable k : nat.
Let v := p4 k.
Lemma uvi3 : uL3 k ++ [lin3k_phi.pA; pD; pD; pD] = pD :: pD :: pB :: pD :: rep pC [lin3k_phi.pA; pD; pD; pD] k.
Proof. unfold uL3. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma uvo3 : uL3 k ++ [lin3k_phi.pA; pD; pD; pD; pC] = pD :: pD :: pB :: pD :: rep pC [lin3k_phi.pA; pD; pD; pD; pC] k.
Proof. unfold uL3. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma uvi3_len : length (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]) = (k + 8)%nat.
Proof. rewrite uvi3. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma uvi3_NF : NF (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]).
Proof. rewrite uvi3. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma uvi3_Tv : 3 * Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]) = 25600 * v + 1280.
Proof.
  rewrite uvi3. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [lin3k_phi.pA; pD; pD; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 4) in T.
  replace (S (S (k + 4))) with (S (k + 5)) by lia. rewrite (pw k 5). fold v in T |- *.
  change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in T. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma uvi3_ok : exists l s, okGS (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]) = Some (l, s) /\ 3 * LpN (k + 7) <= s.
Proof.
  destruct (okGS_repC [lin3k_phi.pA; pD; pD; pD] 341 80 eq_refl k) as (s & E & Hs). rewrite uvi3.
  pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_B _ _ _ (okGS_D _ _ _ E)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 7)%nat with (S (S (S (k + 4)))) by lia. rewrite !LpN_S. lia.
Qed.
Lemma uvo3_ok : exists l s, okGS (uL3 k ++ [lin3k_phi.pA; pD; pD; pD; pC]) = Some (l, s) /\ 3 * LpN (k + 7) <= s.
Proof.
  destruct (okGS_repC [lin3k_phi.pA; pD; pD; pD; pC] 1365 334 eq_refl k) as (s & E & Hs). rewrite uvo3.
  pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_B _ _ _ (okGS_D _ _ _ E)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 7)%nat with (S (S (S (k + 4)))) by lia. rewrite !LpN_S.
  replace (k + 5)%nat with (S (k + 4)) by lia. rewrite LpN_S. pose proof (LpN_pos (k + 4)). lia.
Qed.
Lemma wx3_len : length (wxL3 k) = (k + 9)%nat.
Proof. unfold wxL3. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma w43_len : length (w4L3 k) = (k + 9)%nat.
Proof. unfold w4L3. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wx3_NF : NF (wxL3 k). Proof. unfold wxL3. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma w43_NF : NF (w4L3 k). Proof. unfold w4L3. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wx3_Tv : 3 * Tv (wxL3 k) = 102400 * v + 5180.
Proof.
  unfold wxL3. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [lin3k_phi.pA; pD; pD; pC; pC] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 5) in T.
  replace (S (S (k + 5))) with (S (k + 6)) by lia. rewrite (pw k 6). fold v in T |- *.
  change (p4 6) with 4096 in *. change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in T. change (p4 2) with 16 in T.
  change (p4 1) with 4 in T. lia.
Qed.
Lemma w43_Tv : 3 * Tv (w4L3 k) = 409600 * v + 20720.
Proof.
  unfold w4L3. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [lin3k_phi.pA; pD; pD; pC; pC; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 6) in T.
  replace (S (S (k + 6))) with (S (k + 7)) by lia. rewrite (pw k 7). fold v in T |- *.
  change (p4 7) with 16384 in *. change (p4 6) with 4096 in *. change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in T.
  change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma wx3_ok : okb (wxL3 k) = true.
Proof.
  destruct (okS_repC [lin3k_phi.pA; pD; pD; pC; pC] _ _ eq_refl k) as (s & E & Hs). unfold wxL3.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_B _ _ _ (okS_D _ _ _ E))))).
Qed.
Lemma w43_ok : okb (w4L3 k) = true.
Proof.
  destruct (okS_repC [lin3k_phi.pA; pD; pD; pC; pC; pD] _ _ eq_refl k) as (s & E & Hs). unfold w4L3.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_B _ _ _ (okS_D _ _ _ E)))).
Qed.
End Words3.
Section K3w.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P3 := PL ka 2.
Let k := (ka - 1)%nat.
Let HR3 : RegSz P3. Proof. exact (regPL ka 2 Hk). Qed.
Let v := p4 k.
Let h := (ka + 7)%nat.
Local Open Scope Z_scope.
Let u_v : 4 ^ Z.of_nat ka = 4 * Z.of_N v. Proof. exact (lin3e38_win.u_v ka Hk). Qed.
Let v_ge : 16 <= Z.of_N v. Proof. exact (lin3e38_win.v_ge ka Hk). Qed.
Lemma P3_u : 3 * Z.of_nat P3 = 736 * 4 ^ Z.of_nat ka - 136.
Proof. pose proof (lin3e38_k2.P_u ka Hk) as E. unfold P3. cbn [PL]. unfold Pnx. lia. Qed.
Lemma P3_ka : (64 * ka + 520 <= P3)%nat.
Proof. pose proof (P_ka ka Hk). unfold P3. cbn [PL]. unfold Pnx. lia. Qed.
Lemma c3z3 : 3 * c3z ka = - 8608 * 4 ^ Z.of_nat ka - 899.
Proof. pose proof (lK_Z ka ltac:(lia)) as E. unfold c3z. lia. Qed.
Lemma c3K_m4 : c3K ka h mod 4 = 3.
Proof.
  unfold c3K. rewrite mod_mZ_4. pose proof c3z3 as E. pose proof u_v as Eu.
  assert (E4 : c3z ka = 3 + (- 2869 * Z.of_N v - Z.of_N (lK ka) / 4 - 76) * 4).
  { pose proof (lK_Z ka ltac:(lia)) as EL. unfold c3z. rewrite Eu in *.
    assert (EL4 : Z.of_N (lK ka) = 4 * (Z.of_N (lK ka) / 4) + 1).
    { pose proof (Z.div_mod (Z.of_N (lK ka)) 4 ltac:(lia)) as DM.
      assert (Hm : Z.of_N (lK ka) mod 4 = 1).
      { unfold lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S, N2Z.inj_add, N2Z.inj_mul.
        change (Z.of_N 4) with 4. change (Z.of_N 1) with 1. rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. reflexivity. }
      lia. }
    lia. }
  rewrite E4, Z.mod_add by lia. reflexivity.
Qed.
Lemma pow_m3 t : (ka + 8 <= t)%nat -> exists q, 4 ^ Z.of_nat t = q * mZ h.
Proof.
  intro H. unfold mZ, h. destruct (pow_divide ka Hk 4 (Z.of_nat (S (ka + 7))) (Z.of_nat t) ltac:(lia)) as [q E]. exists q. exact E.
Qed.
Theorem wokG3_K : WokG (AP P3) (ucz3 lin3k_phi.pA) P3 h (c3K ka h) = true.
Proof.
  pose proof P3_ka as HP3. pose proof P3_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv.
  assert (Ek : h = (k + 8)%nat) by (unfold h, k; lia).
  destruct (uvi3_ok k) as (l1 & s1 & E1 & Hs1). destruct (uvo3_ok k) as (l2 & s2 & E2 & Hs2).
  assert (H3L : (3 * LpN (k + 7) + 1 = 65536 * v)%N).
  { rewrite <- pow4_Lp. rewrite (pw k 7). change (p4 7) with 16384%N. fold v. lia. }
  apply (WokG_word (ucz3 lin3k_phi.pA) P3 h (c3K ka h) (uL3 k) l1 s1 l2 s2); cbn [ucz3 uvi uvo ub map unfz]; try lia.
  - exact c3K_m4.
  - rewrite c3K_m4. change (uD (ucz3 lin3k_phi.pA)) with 0.
    assert (EX : (AP P3 + 0 - (c3K ka h - 3)) mod mZ h = Z.of_N (Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]))).
    { destruct (pow_m3 (S P3) ltac:(clear - EP Ek Eu HP3 Hk P3 h k v;lia)) as [q Eq].
      pose proof (Z.div_mod (c3z ka) (mZ h) ltac:(pose proof (mZ_pos h); lia)) as DM. fold (c3K ka h) in DM.
      pose proof (uvi3_Tv k) as ET. fold v in ET. pose proof (Tv_ub (uL3 k ++ [lin3k_phi.pA; pD; pD; pD])) as HU. rewrite uvi3_len, <- Ek in HU.
      pose proof (land3_c3z ka Hk) as EL. fold P3 in EL. rewrite Eq in EL. pose proof (lK_Z ka ltac:(clear - Hk;lia)) as ElK. rewrite Eu in ElK.
      apply (mod3 (Z.of_nat (S h)) _ _ (6 * q + 3 * (c3z ka / mZ h))); [(clear - h;lia)| |].
      - fold (mZ h).
        revert DM EL. generalize (mZ h), (c3z ka / mZ h), (c3K ka h), (AP P3), (c3z ka). intros mm d c A cz DM EL.
        assert (ET' : 3 * Z.of_N (Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD])) = 25600 * Z.of_N v + 1280) by (clear - EP ET Eu Hk P3 h k v;lia).
        revert ET'. generalize (Z.of_N (Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]))). intros T ET'. clear - DM EL ET' ElK Hk P3 h v;lia.
      - assert (HU' : Z.of_N (Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD])) + 4 <= Z.of_N (p4 (S h))) by lia.
        rewrite N2Z.inj_pow, nat_N_Z in HU'. change (Z.of_N 4) with 4 in HU'. lia. }
    rewrite EX. apply N2Z.id.
  - apply uvi3_NF.
  - rewrite uvi3_len. lia.
  - exact E1.
  - exact E2.
Qed.
Theorem mwin3_K : mwin false P3 h h (Z.to_N ((12 * Z.of_nat P3 + 16 + 4 * c3K ka h) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof.
  pose proof P3_ka as HP3. pose proof P3_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv. pose proof c3z3 as Ec.
  assert (Ek : h = S (k + 7)) by (unfold h, k; lia).
  pose proof (wx3_Tv k) as ETx. pose proof (w43_Tv k) as ET4. fold v in ETx, ET4.
  assert (EMn : p4 (S (S h)) = (1048576 * v)%N).
  { rewrite Ek, (pw3 k 7). change (p4 7) with 16384%N. fold v. lia. }
  assert (Ejw : p4 h = (65536 * v)%N).
  { rewrite Ek, (pw k 7). change (p4 7) with 16384%N. fold v. lia. }
  assert (EMz : 4 ^ Z.of_nat (S (S h)) = 1048576 * Z.of_N v).
  { apply (f_equal Z.of_N) in EMn. rewrite N2Z.inj_pow, nat_N_Z in EMn. change (Z.of_N 4) with 4 in EMn. lia. }
  set (xm := Tv (wxL3 k)) in *.
  assert (Hxm : (3 * xm = 102400 * v + 5180)%N) by exact ETx.
  assert (Edm : (12 * Z.of_nat P3 + 16 + 4 * c3K ka h) mod 4 ^ Z.of_nat (S (S h)) = 1048576 * Z.of_N v - Z.of_N xm).
  { pose proof (Z.div_mod (c3z ka) (mZ h) ltac:(pose proof (mZ_pos h); lia)) as DM. fold (c3K ka h) in DM.
    assert (Em : 4 * mZ h = 1048576 * Z.of_N v).
    { rewrite <- EMz. unfold mZ. rewrite (Nat2Z.inj_succ (S h)), Z.pow_succ_r by lia. reflexivity. }
    apply (mod3 (Z.of_nat (S (S h))) _ _ (- 3 * (c3z ka / mZ h) - 3)); [lia| |].
    - rewrite EMz. revert DM Em. generalize (mZ h), (c3z ka / mZ h), (c3K ka h). intros mm d c DM Em.
      assert (Hx : 3 * Z.of_N xm = 102400 * Z.of_N v + 5180) by lia.
      revert Hx. generalize (Z.of_N xm). intros x Hx. clear - DM EP ETx Ec Em Eu Hk Hx Hxm P3 h v xm;nia.
    - rewrite EMz. clear - DM EP ET4 ETx Ec Em Eu HP3 Hk Hv Hxm P3 h k v xm;lia. }
  rewrite Edm.
  assert (Edn : Z.to_N (1048576 * Z.of_N v - Z.of_N xm) = (1048576 * v - xm)%N) by lia.
  rewrite Edn.
  assert (HPv : Z.of_nat P3 <= 982 * Z.of_N v) by (clear - EP Ec Eu HP3 Hk P3 h k v;lia).
  assert (G4 : (4 * N.of_nat (2 * P3 + 1) + 7 <= p4 h)%N) by (rewrite Ejw; (clear - EMn EP ET4 ETx Ec Edm Eu Hk Hv Hxm P3 h k v xm;lia)).
  assert (Gd4 : ((1048576 * v - xm) mod 4 = 0)%N).
  { pose proof (Tv_mod4 (wxL3 k)) as Hm4. fold xm in Hm4.
    pose proof (N.div_mod xm 4 ltac:(clear;lia)) as DM. rewrite Hm4 in DM.
    replace (1048576 * v - xm)%N with ((262144 * v - xm / 4) * 4)%N by (clear - DM Hxm Hv; lia). apply N.Div0.mod_mul. }
  assert (Gd0 : (1048576 * v - xm)%N <> 0%N) by (clear - Hxm Hv; lia).
  assert (Gx : ((p4 (S (S h)) - (1048576 * v - xm)) mod p4 (S (S h)) = xm)%N).
  { rewrite EMn. replace (1048576 * v - (1048576 * v - xm))%N with xm by (clear - Hxm Hv; lia). apply N.mod_small. clear - Hxm Hv. lia. }
  assert (Gl : length (wxL3 k) = S h) by (rewrite wx3_len; unfold h, k; clear - Hk; lia).
  assert (Gs : (xm + 4 * N.of_nat (S P3) + 7 <= p4 (S (S h)))%N) by (rewrite EMn; clear - Hxm HPv Hv; lia).
  assert (Glt : (xm < p4 h)%N) by (rewrite Ejw; clear - Hxm Hv; lia).
  assert (G44 : (4 * xm = Tv (w4L3 k))%N) by (clear - Hxm ET4; lia).
  assert (Gl4 : length (w4L3 k) = (h + 1)%nat) by (rewrite w43_len; unfold h, k; clear - Hk; lia).
  exact (mwinF_word P3 h h _ (wxL3 k) (w4L3 k) ltac:(unfold h; clear; lia) ltac:(clear; lia) ltac:(unfold h; clear - HP3; lia) G4 Gd4 Gd0 Gx (wx3_NF k) Gl (wx3_ok k) Gs Glt G44
           (w43_NF k) Gl4 (w43_ok k)).
Qed.
End K3w.
End lin3e40_w3.

Module lin3e40_l3.
Import lin3k_phi lin3e9_inv lin3e27_geo lin3e35_kap lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_inst lin3e40_lvg lin3e40_reg
 lin3e40_w3.
Local Open Scope Z_scope.
Lemma ClsOb_cz3 : ClsOb (ucz3 lin3k_phi.pA).
Proof. split; [vm_compute; reflexivity|]. split; [apply ucz3_run; left; reflexivity|]. vm_compute. discriminate. Qed.
Lemma uD_cz3 : 0 <= uD (ucz3 lin3k_phi.pA) <= 1000.
Proof. vm_compute. split; discriminate. Qed.
Definition D03K (ka : nat) : Z := 12 * Z.of_nat (PL ka 2) + 16.
Definition M3K (ka : nat) : Z := (4 ^ Z.of_nat (PL ka 2) - (12 * Z.of_nat (PL ka 2) + 16)) / 4.
Definition lo3K (ka : nat) : Z := Z.of_N (RloG (ucz3 lin3k_phi.pA) (PL ka 2)).
Definition c3h (ka : nat) : Z := c3K ka (ka + 7).
Lemma lam3_ge : 2 <= lam3.
Proof. rewrite lam3_eq. apply lamNext_ge. unfold lam2. lia. Qed.
Theorem lvg3_K ka : (3 <= ka)%nat ->
  LvG (ucz3 lin3k_phi.pA) (PL ka 2) (ka + 7) (c3h ka) lam3 (kap3K ka) (lo3K ka) (M3K ka) false (ka + 7) (D03K ka).
Proof.
  intro Hk. exact (lvg_PL (ucz3 lin3k_phi.pA) ka 2 (ka + 7) (c3h ka) lam3 (kap3K ka) false (ka + 7) Hk lam3_ge ClsOb_cz3 uD_cz3
                     (wokG3_K ka Hk) (mwin3_K ka Hk)).
Qed.
Theorem hres3_h ka : (3 <= ka)%nat -> (kap3K ka + (lam3 - 1) * c3h ka) mod mZ (ka + 7) = 0.
Proof.
  intro Hk. apply (hres3_c ka (ka + 7) Hk). unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia.
Qed.
End lin3e40_l3.

Module lin3e40_x.
Import lin3k_phi lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_ncfz lin3e40_lvg lin3e40_clsx.
Local Open Scope Z_scope.
Definition ucf3A : ucl := mkU 3 [lin3k_phi.pA; pDp; pB] [pB; lin3k_phi.pA; pB; pB] 9 8.
Definition ucf3C : ucl := mkU 3 [pC; pDp; pB] [pD; lin3k_phi.pA; pB; pB] 9 8.
Definition clsX : list ucl := [ucb3; ucf3A; ucf3C].
Lemma clsX_uOK : forallb (fun c => uOK c && (ue c <=? 100)%N && (0 <=? uD c) && (uD c <=? 1000))%bool clsX = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ucb3_run : URun ucb3.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucb3 ub uvi uvo udc ue].
  destruct (cxb_run l n x U rr Hn Hx HU) as (t & _ & R & _).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Lemma ucf3A_run : URun ucf3A.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucf3A ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [1%nat])) by (apply Forall_snoc1; [exact HU|lia]).
  destruct (cxf_run l n x (U ++ [1%nat]) rr Hn Hx HU') as (t & _ & R & _).
  replace ([2%nat] ++ U ++ dg [lin3k_phi.pA; pDp; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [1%nat]) ++ [0; 0; 2; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [pB; lin3k_phi.pA; pB; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [1%nat]) ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Lemma ucf3C_run : URun ucf3C.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucf3C ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [0%nat])) by (apply Forall_snoc1; [exact HU|lia]).
  destruct (cxf_run l n x (U ++ [0%nat]) rr Hn Hx HU') as (t & _ & R & _).
  replace ([2%nat] ++ U ++ dg [pC; pDp; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [0%nat]) ++ [0; 0; 2; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [pD; lin3k_phi.pA; pB; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [0%nat]) ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Definition ClsD (cl : ucl) : Prop := ClsOb cl /\ 0 <= uD cl <= 1000.
Theorem clsX_D cl : In cl clsX -> ClsD cl.
Proof.
  intro Hin. pose proof clsX_uOK as HB. rewrite forallb_forall in HB. specialize (HB cl Hin).
  apply andb_prop in HB as [HB H4]. apply andb_prop in HB as [HB H3]. apply andb_prop in HB as [H1 H2].
  apply N.leb_le in H2. apply Z.leb_le in H3, H4.
  split; [|split; assumption]. split; [exact H1|]. split; [|exact H2].
  cbn [clsX In] in Hin. destruct Hin as [<-|[<-|[<-|[]]]]; [exact ucb3_run|exact ucf3A_run|exact ucf3C_run].
Qed.
End lin3e40_x.

Module lin3e40_w4.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e19_can lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr
 lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_sz lin3e27_geo lin3e38_lvl lin3e38_win lin3e15_ucls lin3e15_cross lin3e39_inst lin3e39_ncfz lin3e40_lvg
 lin3e40_reg lin3e40_w3 lin3e40_x.
Local Open Scope N_scope.
Lemma okGS_A v l s : okGS v = Some (l, s) -> 1 <= s -> okGS (lin3k_phi.pA :: v) = Some (4 * l + 1, s - 1).
Proof. intros H Hs. cbn [okGS]. rewrite H. cbn [okG1]. destruct (N.leb_spec 1 s); [reflexivity|lia]. Qed.
Lemma okGS_C v l s : okGS v = Some (l, s) -> okGS (pC :: v) = Some (4 * l + 1, s + 2 * l).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
Definition tL4 : list ps := [pB; pC; pB; pD; pB].
Definition uL4 (k : nat) : list ps := pD :: pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC tL4 k.
Definition txL4 : list ps := [pB; pC; pB; pD; pB; lin3k_phi.pA; pC].
Definition wxL4 (k : nat) : list ps := pD :: pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC txL4 k.
Definition w4L4 (k : nat) : list ps := pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC (txL4 ++ [pD]) k.
Section Words4.
Variable k : nat.
Let v := p4 k.
Lemma uvi4 : uL4 k ++ [pB] = pD :: pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC (tL4 ++ [pB]) k.
Proof. unfold uL4. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma uvo4 : uL4 k ++ [pB; pB] = pD :: pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC (tL4 ++ [pB; pB]) k.
Proof. unfold uL4. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma uvi4_len : length (uL4 k ++ [pB]) = (k + 12)%nat.
Proof. rewrite uvi4. cbn [length tL4 app]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma uvi4_NF : NF (uL4 k ++ [pB]).
Proof. rewrite uvi4. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma uvi4_Tv : 3 * Tv (uL4 k ++ [pB]) = 4096000 * v + 12920.
Proof.
  rewrite uvi4. cbn [tL4 app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pC; pB; pD; pB; pB] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 6) in T.
  replace (S (S (S (S (k + 6))))) with (S (k + 9)) by lia. replace (S (S (S (k + 6)))) with (S (k + 8)) by lia.
  rewrite (pw k 6), (pw k 8), (pw k 9). fold v in T |- *.
  change (p4 9) with 262144 in *. change (p4 8) with 65536 in *. change (p4 7) with 16384 in *. change (p4 6) with 4096 in *.
  change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in *. change (p4 2) with 16 in *. change (p4 1) with 4 in *.
  lia.
Qed.
Lemma uvi4_ok : exists l s, okGS (uL4 k ++ [pB]) = Some (l, s) /\ 3 * LpN (k + 11) <= s.
Proof.
  destruct (okGS_repC (tL4 ++ [pB]) 5461 2197 eq_refl k) as (s & E & Hs). rewrite uvi4.
  pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_C _ _ _ (okGS_C _ _ _ (okGS_D _ _ _ (okGS_A _ _ _ E ltac:(lia))))))) as E3.
  eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length tL4 app]. replace (k + 11)%nat with (S (S (S (S (S (k + 6)))))) by lia. rewrite !LpN_S. lia.
Qed.
Lemma uvo4_ok : exists l s, okGS (uL4 k ++ [pB; pB]) = Some (l, s) /\ 3 * LpN (k + 11) <= s.
Proof.
  destruct (okGS_repC (tL4 ++ [pB; pB]) 21845 8809 eq_refl k) as (s & E & Hs). rewrite uvo4.
  pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_C _ _ _ (okGS_C _ _ _ (okGS_D _ _ _ (okGS_A _ _ _ E ltac:(lia))))))) as E3.
  eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length tL4 app]. replace (k + 11)%nat with (S (S (S (S (k + 7))))) by lia. rewrite !LpN_S.
  pose proof (LpN_pos (k + 7)). lia.
Qed.
Lemma wx4_len : length (wxL4 k) = (k + 13)%nat.
Proof. unfold wxL4, txL4. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma w44_len : length (w4L4 k) = (k + 13)%nat.
Proof. unfold w4L4, txL4. cbn [length app]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wx4_NF : NF (wxL4 k). Proof. unfold wxL4. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma w44_NF : NF (w4L4 k). Proof. unfold w4L4. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wx4_Tv : 3 * Tv (wxL4 k) = 16384000 * v + 51740.
Proof.
  unfold wxL4, txL4. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pC; pB; pD; pB; lin3k_phi.pA; pC] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 7) in T.
  replace (S (S (S (S (k + 7))))) with (S (k + 10)) by lia. replace (S (S (S (k + 7)))) with (S (k + 9)) by lia.
  rewrite (pw k 7), (pw k 9), (pw k 10). fold v in T |- *.
  change (p4 10) with 1048576 in *. change (p4 9) with 262144 in *. change (p4 8) with 65536 in *. change (p4 7) with 16384 in *. change (p4 6) with 4096 in *.
  change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in *. change (p4 2) with 16 in *. change (p4 1) with 4 in *.
  lia.
Qed.
Lemma w44_Tv : 3 * Tv (w4L4 k) = 65536000 * v + 206960.
Proof.
  unfold w4L4, txL4. cbn [app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pC; pB; pD; pB; lin3k_phi.pA; pC; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 8) in T.
  replace (S (S (S (S (k + 8))))) with (S (k + 11)) by lia. replace (S (S (S (k + 8)))) with (S (k + 10)) by (clear;lia).
  rewrite (pw k 8), (pw k 10), (pw k 11). fold v in T |- *.
  change (p4 11) with 4194304 in *. change (p4 10) with 1048576 in *. change (p4 9) with 262144 in *. change (p4 8) with 65536 in *. change (p4 7) with 16384 in *. change (p4 6) with 4096 in *.
  change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in *. change (p4 2) with 16 in *. change (p4 1) with 4 in *.
  lia.
Qed.
Lemma wx4_ok : okb (wxL4 k) = true.
Proof.
  destruct (okS_repC txL4 21845 8806 eq_refl k) as (s & E & Hs). unfold wxL4.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_C _ _ _ (okS_C _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))))))).
Qed.
Lemma w44_ok : okb (w4L4 k) = true.
Proof.
  destruct (okS_repC (txL4 ++ [pD]) 87381 35249 eq_refl k) as (s & E & Hs). unfold w4L4.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_C _ _ _ (okS_C _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia))))))).
Qed.
End Words4.
Section K4w.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P3 := PL ka 2.
Let P4 := PL ka 3.
Let k := (ka - 3)%nat.
Let HR4 : RegSz P4. Proof. exact (regPL ka 3 Hk). Qed.
Let v := p4 k.
Let h := (ka + 9)%nat.
Local Open Scope Z_scope.
Definition c4h : Z := cT ka 2 mod mZ (ka + 9).
Let u_v : 4 ^ Z.of_nat ka = 64 * Z.of_N v.
Proof.
  unfold v. rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 4) with 4. replace (Z.of_nat ka) with (3 + Z.of_nat k) by (unfold k; lia).
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Let v_ge : 1 <= Z.of_N v. Proof. unfold v. pose proof (p4_pos k). lia. Qed.
Lemma P4_u : 3 * Z.of_nat P4 = 2944 * 4 ^ Z.of_nat ka - 520.
Proof. pose proof (P3_u ka Hk) as E. unfold P4. change (PL ka 3) with (Pnx (PL ka 2)). unfold Pnx. lia. Qed.
Lemma P4_ka : (256 * ka + 2088 <= P4)%nat.
Proof. pose proof (P3_ka ka Hk). unfold P4. change (PL ka 3) with (Pnx (PL ka 2)). unfold Pnx. lia. Qed.
Let Hj : (2 * S h <= PbK ka)%nat. Proof. unfold h, PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma pow_m4 t : (ka + 10 <= t)%nat -> exists q, 4 ^ Z.of_nat t = q * mZ h.
Proof.
  intro H. unfold mZ, h. destruct (pow_divide ka Hk 4 (Z.of_nat (S (ka + 9))) (Z.of_nat t) ltac:(lia)) as [q E]. exists q. exact E.
Qed.
Lemma land4 : exists W, AP P4 - (c4h - 3) = Z.of_N (Tv (uL4 k ++ [pB])) + W * mZ h.
Proof.
  destruct (yT_next ka Hk 1) as [t Ey]. unfold yT in Ey. change (PL ka (S (S 1))) with P4 in Ey. change (PL ka (S 1)) with P3 in Ey.
  destruct (c3_form ka h Hk Hj) as [t' Ec]. pose proof (land3_c3z ka Hk) as EL. fold P3 in EL.
  destruct (pow_m4 (S P3) ltac:(pose proof (P3_ka ka Hk); unfold P3; lia)) as [q Eq].
  assert (DM : cT ka 2 = mZ h * (cT ka 2 / mZ h) + c4h).
  { unfold c4h, h. apply Z.div_mod. pose proof (mZ_pos (ka + 9)). lia. }
  pose proof (uvi4_Tv k) as ET. fold v in ET. pose proof (lK_Z ka ltac:(lia)) as ElK. rewrite u_v in ElK.
  assert (ET' : 3 * Z.of_N (Tv (uL4 k ++ [pB])) = 4096000 * Z.of_N v + 12920) by lia.
  exists (- 10 * t' + cT ka 2 / mZ h + q * (20 + t)).
  rewrite Eq in Ey, EL. rewrite Ec in Ey.
  revert Ey EL DM ET' ElK.
  generalize (cT ka 2 / mZ h). generalize (mZ h).
  generalize (AP P4), (AP P3), (cT ka 2), (c3z ka), c4h, (Z.of_N (Tv (uL4 k ++ [pB]))), (Z.of_N (lK ka)), (Z.of_N v).
  clear. intros A4 A3 c2 c3 c T l vv mm d Ey EL DM ET' ElK.
  replace (T + (- 10 * t' + d + q * (20 + t)) * mm) with (T - 10 * (mm * t') + mm * d + 20 * (q * mm) + q * mm * t) by ring.
  revert Ey EL DM. generalize (q * mm * t), (q * mm), (mm * d), (mm * t'). intros f e b a Ey EL DM. lia.
Qed.
Lemma c4h_m4 : c4h mod 4 = 3.
Proof. unfold c4h. rewrite mod_mZ_4. exact (cT_mod4 ka Hk 2). Qed.
Theorem wokG4_K : WokG (AP P4) ucb3 P4 h c4h = true.
Proof.
  pose proof P4_ka as HP4. pose proof P4_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv.
  assert (Ek : h = (k + 12)%nat) by (unfold h, k; lia).
  destruct (uvi4_ok k) as (l1 & s1 & E1 & Hs1). destruct (uvo4_ok k) as (l2 & s2 & E2 & Hs2).
  assert (H3L : (3 * LpN (k + 11) + 1 = 16777216 * v)%N).
  { rewrite <- pow4_Lp. rewrite (pw k 11). change (p4 11) with 4194304%N. fold v. lia. }
  apply (WokG_word ucb3 P4 h c4h (uL4 k) l1 s1 l2 s2); cbn [ucb3 uvi uvo ub map unfz]; try lia.
  - exact c4h_m4.
  - rewrite c4h_m4. change (uD ucb3) with 0.
    destruct land4 as [W EW]. pose proof (Tv_ub (uL4 k ++ [pB])) as HU. rewrite uvi4_len, <- Ek in HU.
    replace (AP P4 + 0 - (c4h - 3)) with (Z.of_N (Tv (uL4 k ++ [pB])) + W * mZ h) by (revert EW; generalize (W * mZ h), (AP P4), c4h, (Z.of_N (Tv (uL4 k ++ [pB]))); clear; intros; lia).
    rewrite Z_mod_plus_full, Z.mod_small; [apply N2Z.id|].
    assert (HU' : Z.of_N (Tv (uL4 k ++ [pB])) + 4 <= Z.of_N (p4 (S h))) by lia.
    rewrite N2Z.inj_pow, nat_N_Z in HU'. change (Z.of_N 4) with 4 in HU'. unfold mZ. lia.
  - apply uvi4_NF.
  - rewrite uvi4_len. lia.
  - exact E1.
  - exact E2.
Qed.
Theorem mwin4_K : mwin false P4 h h (Z.to_N ((12 * Z.of_nat P4 + 16 + 4 * c4h) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof.
  pose proof P4_ka as HP4. pose proof P4_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv.
  assert (Ek : h = S (k + 11)) by (unfold h, k; lia).
  pose proof (wx4_Tv k) as ETx. pose proof (w44_Tv k) as ET4. pose proof (uvi4_Tv k) as ETu. fold v in ETx, ET4, ETu.
  assert (EMn : p4 (S (S h)) = (268435456 * v)%N).
  { rewrite Ek, (pw3 k 11). change (p4 11) with 4194304%N. fold v. lia. }
  assert (Ejw : p4 h = (16777216 * v)%N).
  { rewrite Ek, (pw k 11). change (p4 11) with 4194304%N. fold v. lia. }
  assert (EMz : 4 ^ Z.of_nat (S (S h)) = 268435456 * Z.of_N v).
  { apply (f_equal Z.of_N) in EMn. rewrite N2Z.inj_pow, nat_N_Z in EMn. change (Z.of_N 4) with 4 in EMn. lia. }
  set (xm := Tv (wxL4 k)) in *.
  assert (Hxm : (3 * xm = 16384000 * v + 51740)%N) by exact ETx.
  assert (Edm : (12 * Z.of_nat P4 + 16 + 4 * c4h) mod 4 ^ Z.of_nat (S (S h)) = 268435456 * Z.of_N v - Z.of_N xm).
  { destruct land4 as [W EW]. rewrite (AP_R P4 HR4) in EW. pose proof (pow4_L P4) as EL4.
    destruct (pow_m4 (S P4) ltac:(unfold P4 in *; lia)) as [q Eq]. rewrite Eq in EL4.
    assert (Em : 4 * mZ h = 268435456 * Z.of_N v).
    { rewrite <- EMz. unfold mZ. rewrite (Nat2Z.inj_succ (S h)), Z.pow_succ_r by lia. reflexivity. }
    rewrite EMz.
    assert (E : 12 * Z.of_nat P4 + 16 + 4 * c4h = 268435456 * Z.of_N v - Z.of_N xm + (2 * q - W - 1) * (268435456 * Z.of_N v)).
    { assert (Hx : 3 * Z.of_N xm = 16384000 * Z.of_N v + 51740) by lia.
      assert (Hu : 3 * Z.of_N (Tv (uL4 k ++ [pB])) = 4096000 * Z.of_N v + 12920) by (clear - ET4 ETu EW P4 h k v;lia).
      revert EW EL4 Em Hx Hu. generalize (mZ h), (Z.of_N (LpN P4)), (Z.of_N xm), (Z.of_N (Tv (uL4 k ++ [pB]))), c4h, (Z.of_nat P4), (Z.of_N v).
      clear. intros mm L x T c P vv EW EL4 Em Hx Hu.
      replace ((2 * q - W - 1) * (268435456 * vv)) with (2 * (q * (268435456 * vv)) - W * (268435456 * vv) - 268435456 * vv) by ring.
      rewrite <- Em. replace (q * (4 * mm)) with (4 * (q * mm)) by ring. replace (W * (4 * mm)) with (4 * (W * mm)) by ring.
      revert EW EL4. generalize (q * mm), (W * mm). intros e w EW EL4. lia. }
    rewrite E, Z_mod_plus_full. apply Z.mod_small. clear - E EP ET4 ETu ETx EW Eq Eu HP4 Hxm P4 h k v xm;lia. }
  rewrite Edm.
  assert (Edn : Z.to_N (268435456 * Z.of_N v - Z.of_N xm) = (268435456 * v - xm)%N) by (clear - v xm;lia).
  rewrite Edn.
  assert (HPv : Z.of_nat P4 <= 62806 * Z.of_N v) by (clear - EMn EP ET4 ETx Edm Eu HP4 Hxm P4 h k v xm;lia).
  assert (G4 : (4 * N.of_nat (2 * P4 + 1) + 7 <= p4 h)%N) by (rewrite Ejw; (clear - EMn EP ET4 ETu ETx Edm Eu HP4 Hxm P4 h k v xm;lia)).
  assert (Gd4 : ((268435456 * v - xm) mod 4 = 0)%N).
  { pose proof (Tv_mod4 (wxL4 k)) as Hm4. fold xm in Hm4.
    pose proof (N.div_mod xm 4 ltac:(clear;lia)) as DM. rewrite Hm4 in DM.
    replace (268435456 * v - xm)%N with ((67108864 * v - xm / 4) * 4)%N by (clear - DM Hxm Hv; lia). apply N.Div0.mod_mul. }
  assert (Gd0 : (268435456 * v - xm)%N <> 0%N) by (clear - Hxm Hv; lia).
  assert (Gx : ((p4 (S (S h)) - (268435456 * v - xm)) mod p4 (S (S h)) = xm)%N).
  { rewrite EMn. replace (268435456 * v - (268435456 * v - xm))%N with xm by (clear - Hxm Hv; lia). apply N.mod_small. clear - Hxm Hv. lia. }
  assert (Gl : length (wxL4 k) = S h) by (rewrite wx4_len; unfold h, k; clear - Hk; lia).
  assert (Gs : (xm + 4 * N.of_nat (S P4) + 7 <= p4 (S (S h)))%N) by (rewrite EMn; clear - Hxm HPv Hv; lia).
  assert (Glt : (xm < p4 h)%N) by (rewrite Ejw; clear - Hxm Hv; lia).
  assert (G44 : (4 * xm = Tv (w4L4 k))%N) by (clear - Hxm ET4; lia).
  assert (Gl4 : length (w4L4 k) = (h + 1)%nat) by (rewrite w44_len; unfold h, k; clear - Hk; lia).
  exact (mwinF_word P4 h h _ (wxL4 k) (w4L4 k) ltac:(unfold h; clear; lia) ltac:(clear; lia) ltac:(unfold h; clear - HP4; lia) G4 Gd4 Gd0 Gx (wx4_NF k) Gl (wx4_ok k) Gs Glt G44
           (w44_NF k) Gl4 (w44_ok k)).
Qed.
End K4w.
Local Open Scope Z_scope.
Lemma lamT_ge : forall i, 2 <= lamT i.
Proof. induction i as [|i IH]; [unfold lamT, lam2; lia|]. change (lamT (S i)) with (lamNext (lamT i)). apply lamNext_ge. exact IH. Qed.
Definition D04K (ka : nat) : Z := 12 * Z.of_nat (PL ka 3) + 16.
Definition M4K (ka : nat) : Z := (4 ^ Z.of_nat (PL ka 3) - (12 * Z.of_nat (PL ka 3) + 16)) / 4.
Definition lo4K (ka : nat) : Z := Z.of_N (RloG ucb3 (PL ka 3)).
Theorem lvg4_K ka : (3 <= ka)%nat ->
  LvG ucb3 (PL ka 3) (ka + 9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false (ka + 9) (D04K ka).
Proof.
  intro Hk. destruct (clsX_D ucb3 (or_introl eq_refl)) as [HC HD].
  exact (lvg_PL ucb3 ka 3 (ka + 9) (c4h ka) (lamT 2) (kapT ka 2) false (ka + 9) Hk (lamT_ge 2) HC HD (wokG4_K ka Hk) (mwin4_K ka Hk)).
Qed.
End lin3e40_w4.

Module lin3e267_words.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e22_climb lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_win lin3e15_cross lin3e40_w3 lin3e40_w4.
Local Open Scope N_scope.
Definition ti5 := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC].
Definition u5 (k:nat) := pD :: pD :: pD :: lin3k_phi.pA :: pC :: pD :: pD :: rep pC ti5 k.
Lemma u5_len k : length (u5 k ++ [lin3k_phi.pA;pD;pB]) = (k+14)%nat.
Proof. unfold u5. cbn [app]. rewrite rep_app. cbn [length]. rewrite rep_len. cbn [length ti5 app]. lia. Qed.
Lemma u5_NF k : NF (u5 k ++ [lin3k_phi.pA;pD;pB]).
Proof. unfold u5. cbn [app]. rewrite rep_app. repeat constructor. apply rep_NF;repeat constructor. Qed.
Lemma u5_Tv k : 3 * Tv (u5 k ++ [lin3k_phi.pA;pD;pB]) = 40960000 * p4 k + 129368.
Proof.
 unfold u5. cbn [app]. rewrite rep_app. unfold ti5. cbn [app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
 pose proof (rep_Tv pC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;lin3k_phi.pA;pD;pB] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 7) in T.
 replace (S (S (S (S (k+7))))) with (S (k+10)) by lia.
 replace (S (S (S (k+7)))) with (S (k+9)) by lia.
 rewrite (pw k 7), (pw k 9), (pw k 10).
 change (p4 10) with 1048576 in *.
 change (p4 9) with 262144 in *.
 change (p4 8) with 65536 in *.
 change (p4 7) with 16384 in *.
 change (p4 6) with 4096 in *.
 change (p4 5) with 1024 in *.
 change (p4 4) with 256 in *.
 change (p4 3) with 64 in *.
 change (p4 2) with 16 in *.
 change (p4 1) with 4 in *.
 lia.
Qed.
Lemma u5_ok3 k : exists l s, okGS (u5 k ++ [lin3k_phi.pA;pDp;pB]) = Some (l,s) /\ 3*LpN (k+13)<=s.
Proof.
 destruct (okGS_repC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;lin3k_phi.pA;pDp;pB] 21845 186 eq_refl k) as (s & E & Hs).
 unfold u5. cbn [app]. rewrite rep_app. unfold ti5. cbn [app].
 pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_D _ _ _ (okGS_A _ _ _ (okGS_C _ _ _ (okGS_D _ _ _ (okGS_D _ _ _ E))) ltac:(lia))))) as F. eexists _,_. split;[exact F|].
 rewrite rep_len. cbn [length]. replace (k+13)%nat with (S (S (S (S (S (S (k+7))))))) by lia.
 rewrite !LpN_S. lia.
Qed.
Lemma u5_ok4 k : exists l s, okGS (u5 k ++ [pB;lin3k_phi.pA;pB;pB]) = Some (l,s) /\ 3*LpN (k+13)<=s.
Proof.
 destruct (okGS_repC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;pB;pB] 87381 766 eq_refl k) as (s & E & Hs).
 unfold u5. cbn [app]. rewrite rep_app. unfold ti5. cbn [app].
 pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_D _ _ _ (okGS_A _ _ _ (okGS_C _ _ _ (okGS_D _ _ _ (okGS_D _ _ _ E))) ltac:(lia))))) as F. eexists _,_. split;[exact F|].
 rewrite rep_len. cbn [length]. replace (k+13)%nat with (S (S (S (S (S (k+8)))))) by lia.
 rewrite !LpN_S. lia.
Qed.
Definition tm5 := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC].
Definition xm5 (k:nat) := pD :: pD :: pD :: lin3k_phi.pA :: pC :: pD :: pD :: rep pC tm5 k.
Lemma xm5_len k : length (xm5 k) = (k+15)%nat.
Proof. unfold xm5. cbn [length]. rewrite rep_len. cbn [length tm5 app]. lia. Qed.
Lemma xm5_NF k : NF (xm5 k).
Proof. unfold xm5. repeat constructor. apply rep_NF;repeat constructor. Qed.
Lemma xm5_Tv k : 3 * Tv (xm5 k) = 163840000 * p4 k + 517340.
Proof.
 unfold xm5. unfold tm5. cbn [app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
 pose proof (rep_Tv pC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 8) in T.
 replace (S (S (S (S (k+8))))) with (S (k+11)) by lia.
 replace (S (S (S (k+8)))) with (S (k+10)) by lia.
 rewrite (pw k 8), (pw k 10), (pw k 11).
 change (p4 11) with 4194304 in *.
 change (p4 10) with 1048576 in *.
 change (p4 9) with 262144 in *.
 change (p4 8) with 65536 in *.
 change (p4 7) with 16384 in *.
 change (p4 6) with 4096 in *.
 change (p4 5) with 1024 in *.
 change (p4 4) with 256 in *.
 change (p4 3) with 64 in *.
 change (p4 2) with 16 in *.
 change (p4 1) with 4 in *.
 lia.
Qed.
Lemma xm5_ok k : okb (xm5 k)=true.
Proof.
 destruct (okS_repC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC] 87381 763 eq_refl k) as (s & E & Hs).
 unfold xm5. unfold tm5. cbn [app].
 exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ (okS_C _ _ _ (okS_D _ _ _ (okS_D _ _ _ E))) ltac:(lia)))))).
Qed.
Definition ts5 := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pD].
Definition shift5 (k:nat) := pD :: pD :: lin3k_phi.pA :: pC :: pD :: pD :: rep pC ts5 k.
Lemma shift5_len k : length (shift5 k) = (k+15)%nat.
Proof. unfold shift5. cbn [length]. rewrite rep_len. cbn [length ts5 app]. lia. Qed.
Lemma shift5_NF k : NF (shift5 k).
Proof. unfold shift5. repeat constructor. apply rep_NF;repeat constructor. Qed.
Lemma shift5_Tv k : 3 * Tv (shift5 k) = 655360000 * p4 k + 2069360.
Proof.
 unfold shift5. unfold ts5. cbn [app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
 pose proof (rep_Tv pC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 9) in T.
 replace (S (S (S (S (k+9))))) with (S (k+12)) by lia.
 replace (S (S (S (k+9)))) with (S (k+11)) by lia.
 rewrite (pw k 9), (pw k 11), (pw k 12).
 change (p4 12) with 16777216 in *.
 change (p4 11) with 4194304 in *.
 change (p4 10) with 1048576 in *.
 change (p4 9) with 262144 in *.
 change (p4 8) with 65536 in *.
 change (p4 7) with 16384 in *.
 change (p4 6) with 4096 in *.
 change (p4 5) with 1024 in *.
 change (p4 4) with 256 in *.
 change (p4 3) with 64 in *.
 change (p4 2) with 16 in *.
 change (p4 1) with 4 in *.
 lia.
Qed.
Lemma shift5_ok k : okb (shift5 k)=true.
Proof.
 destruct (okS_repC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pD] 349525 3078 eq_refl k) as (s & E & Hs).
 unfold shift5. unfold ts5. cbn [app].
 exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ (okS_C _ _ _ (okS_D _ _ _ (okS_D _ _ _ E))) ltac:(lia))))).
Qed.
End lin3e267_words.

Module lin3e305_rate.
Import lin3e27_geo lin3e39_inst lin3e40_w4.
Local Open Scope Z_scope.
Definition depth_unit i := Z.of_nat (4^i).
Lemma depth_pos i : 1<=depth_unit i.
Proof. unfold depth_unit. pose proof (Nat.pow_nonzero 4 i ltac:(lia)). lia. Qed.
Lemma depth_step i : depth_unit (S i)=4*depth_unit i.
Proof. unfold depth_unit. rewrite Nat.pow_succ_r',Nat2Z.inj_mul. reflexivity. Qed.
Lemma lam_fourth l : 2<=l -> 4*lamNext l<=(4*l)^4.
Proof.
 intro L. unfold lamNext.
 eapply Z.le_trans with (4*(l*(4*l))^2).
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.pow_le_mono_l;unfold muL;nia.
 - replace (4*(l*(4*l))^2) with (64*l^4) by ring.
   replace ((4*l)^4) with (256*l^4) by ring.
   pose proof (Z.pow_nonneg l 4 ltac:(lia)). lia.
Qed.
Lemma multiplier_size i : 4*lamT i<=2^(38*depth_unit i).
Proof.
 induction i as [|i IH].
 - change (4*68317413376<=2^38). lia.
 - change (4*lamNext (lamT i)<=2^(38*depth_unit (S i))).
   rewrite depth_step. replace (38*(4*depth_unit i)) with (38*depth_unit i*4) by ring.
   rewrite Z.pow_mul_r by (pose proof (depth_pos i);lia).
   pose proof (lamT_ge i) as L.
   eapply Z.le_trans;[apply lam_fourth;exact L|apply Z.pow_le_mono_l;lia].
Qed.
Local Opaque depth_unit.
Lemma period_rate i t :
 lamNext (lamT i)^Z.of_nat t<=2^(152*depth_unit i*Z.of_nat t).
Proof.
 pose proof (multiplier_size (S i)) as H.
 rewrite depth_step in H. change (4*lamNext (lamT i)<=2^(38*(4*depth_unit i))) in H.
 replace (38*(4*depth_unit i)) with (152*depth_unit i) in H by ring.
 rewrite Z.pow_mul_r by (pose proof (depth_pos i);lia).
 pose proof (lamNext_ge _ (lamT_ge i)). apply Z.pow_le_mono_l;lia.
Qed.
Lemma transfer_rate i :
 2^14*lamT i^3<=2^(129*depth_unit i).
Proof.
 pose proof (multiplier_size i) as H. pose proof (lamT_ge i).
 pose proof (depth_pos i) as U.
 eapply Z.le_trans with (2^14*(2^(38*depth_unit i))^3).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
End lin3e305_rate.

Module lin3e311_bits.
Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Lemma transfer_bits :
 2^153*lamT 0^Z.of_nat (78-1)<=muL (lamT 0)^Z.of_nat (78-1) /\ 2^105<=lamT 0^3.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma refusal_bits :
 2^47*lamT 1^Z.of_nat 24<=muL (lamT 1)^Z.of_nat 24 /\ 2^1775<=lamT 1^Z.of_nat 12.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma visit_bits : lamT 1<=2^148 /\ lamT 2<=2^596.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
End lin3e311_bits.

Module lin3e656_cost.
Import lin3e15_ucls lin3e15_inst lin3e39_ncfz lin3e40_x lin3k_phi lin3e15_psi.
Local Open Scope N_scope.
Definition next_cost c := exists v,
 okG v /\ length v=length (uvi c) /\ idx v+1=idx (uvi c) /\
 2<=idx (uvi c) /\ (Ev (uvi c)-Ev v=4)%Z.
Lemma cz_cost : next_cost (ucz3 lin3k_phi.pA).
Proof. exists [lin3k_phi.pA;pD;pD;pDp]. vm_compute. repeat split;try reflexivity;discriminate. Qed.
Lemma cb_cost : next_cost ucb3.
Proof. exists [pBp]. vm_compute. repeat split;try reflexivity;discriminate. Qed.
Lemma cf_cost : next_cost ucf3A.
Proof. exists [pB;lin3k_phi.pA;pBp]. vm_compute. repeat split;try reflexivity;discriminate. Qed.
End lin3e656_cost.

Module lin3e774_residue.
Import Individual62 lin3s7_blk lin3e9_inv lin3e38_sz lin3k_phi lin3e772_index lin3e35_hcr lin3e38_lvl lin3e40_w4.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e9_unit.AP.
Definition scale (p:nat) := 4^Z.of_nat p.
Lemma scaleS p : scale (S p)=4*scale p.
Proof. unfold scale. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma scale_add p n : scale (p+n)=scale p*scale n.
Proof. unfold scale. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma scale_pos p : 0<scale p.
Proof. unfold scale. apply Z.pow_pos_nonneg;lia. Qed.
Lemma scale_div n p : (n<=p)%nat -> exists z,scale p=z*scale n.
Proof. intro H. exists (scale (p-n)). rewrite <-scale_add. f_equal. lia. Qed.
Definition middle P x :=
 112*scale P<15*chargeAt P x /\ chargeAt P x<8*scale P+3*Z.of_nat P+12.
Definition startT P x := 8*scale P-chargeAt P x.
Definition marginSize P := 5*Z.of_nat (2*P+1)+16.
Theorem third_digit k x :
 let P:=PL k 3 in let h:=(k+9)%nat in let M:=scale (S (S h)) in
 (3<=k)%nat -> x mod mZ h=c4h k ->
 exists d z, startT P x=d+z*M /\ marginSize P<d /\ d+marginSize P<M /\
 marginSize P<scale h.
Proof.
 intros P h M K R.
 destruct (land4 k K) as [w W]. rewrite (AP_R _ (regPL k 3 K)) in W.
 pose proof (P4_u k K) as U. pose proof (P4_ka k K) as Size.
 fold P h in W,U,Size.
 set (V:=Z.of_N (Tv (uL4 (k-3)++[pB]))).
 destruct (scale_div (S h) P ltac:(unfold h;lia)) as [v E].
 change (scale P=v*mZ h) in E.
 pose proof (pow4_L P) as L. fold (scale (S P)) in L. rewrite scaleS in L.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 rewrite R in B.
 assert (Em:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 exists (4*V+20),(-6*v+w-x/mZ h).
 split.
 - unfold startT,chargeAt. rewrite Em.
   replace ((-6*v+w-x/mZ h)*(4*mZ h)) with
    (-24*(v*mZ h)+4*(w*mZ h)-4*(mZ h*(x/mZ h))) by ring.
   unfold V. lia.
 - pose proof (uvi4_Tv (k-3)) as F.
   apply (f_equal Z.of_N) in F. rewrite !N2Z.inj_add,!N2Z.inj_mul in F.
   fold V in F. change (Z.of_N 4096000) with 4096000 in F. change (Z.of_N 12920) with 12920 in F.
   assert (Ev:4^Z.of_nat k=64*Z.of_N (4^N.of_nat (k-3))%N).
   { rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
     replace (Z.of_nat k) with (3+Z.of_nat (k-3)) at 1 by (clear - E K L P h;lia). rewrite Z.pow_add_r by (clear - E L P h;lia). reflexivity. }
   assert (Mh:scale h=262144*4^Z.of_nat k).
   { unfold h. rewrite scale_add,Z.mul_comm. reflexivity. }
   unfold marginSize,M. rewrite !scaleS.
   pose proof (scale_pos k). unfold scale in H. repeat split;lia.
Qed.
End lin3e774_residue.

Module lin3e774_clock.
Import lin3e774_residue.
Local Open Scope Z_scope.
Definition clock p x (t n:nat) T :=
 (t+n=p)%nat /\ scale t<=8*scale n-15*T /\
 (if Nat.eqb t 0 then T=x else
  exists m,1<=m /\ T+scale (S (S n))*m=scale t*x+2*scale (S n)).
Definition digits p h x :=
 (3*h+4<=p)%nat /\
 exists d z, x=d+z*scale (S (S h)) /\ marginSize p<d /\
 d+marginSize p<scale (S (S h)) /\ marginSize p<scale h.
Lemma first_clock p x : 15*x<8*scale p -> clock p x 0 p x.
Proof. intro H. unfold clock. change (scale 0) with 1. repeat split;lia. Qed.
Lemma next_clock p x t n T : clock p x t (S n) T ->
 clock p x (S t) n (4*T-2*scale (S n)).
Proof.
 intros (P & D & E). unfold clock. rewrite (scaleS n) in D. rewrite (scaleS t),(scaleS (S n)),(scaleS n).
 split;[lia|]. split;[(clear - D;lia)|].
 destruct t as [|t].
 - change (scale 0) with 1. exists 1. change (T=x) in E. split;lia.
 - destruct E as (m & M & E). exists (16*m-7). split;[lia|].
   rewrite (scaleS (S (S n))), (scaleS (S n)), (scaleS n) in E. nia.
Qed.
Lemma clock_left p h x t n T : digits p h x -> clock p x t n T -> 0<=T ->
 (t<=n+1 /\ h+1<n)%nat.
Proof.
 intros [P _] [J [D _]] B.
 assert (K:(t<=n+1)%nat).
 { destruct (Nat.le_gt_cases t (n+1)) as [I|I];[assumption|].
   assert (H:scale (S (S n))<=scale t) by (unfold scale;apply Z.pow_le_mono_r;lia).
   rewrite !scaleS in H. pose proof (scale_pos n). lia. }
 lia.
Qed.
Lemma far_enough p h x t n T : digits p h x -> clock p x t n T ->
 (h<=n)%nat -> T<0 -> T< -marginSize p.
Proof.
 intros (P & d & z & E & D & B & R) (J & F & M) N Neg.
 assert (L:0<marginSize p) by (unfold marginSize;lia).
 assert (G:exists b,T=scale t*x+b*scale (S n)).
 { destruct t.
   - exists 0. change (scale 0) with 1. change (T=x) in M. lia.
   - destruct M as (m & _ & U). exists (2-4*m). rewrite (scaleS (S n)) in U. nia. }
 destruct G as [b G].
 destruct (Nat.lt_ge_cases t h) as [I|I].
 - destruct (scale_div (t+S (S h)) (S n) ltac:(lia)) as [v V].
   rewrite scale_add in V.
   assert (A:T=scale t*(d+(z+b*v)*scale (S (S h)))) by (rewrite G,E,V;ring).
   pose proof (scale_pos t) as Q. pose proof (scale_pos (S (S h))) as U.
   assert (Y:z+b*v<= -1).
   { destruct (Z_le_gt_dec (z+b*v) (-1));[lia|].
     assert (0<d+(z+b*v)*scale (S (S h))) by (clear - B D E L U g;nia). clear - A D E G H L Neg Q U V g;nia. }
   assert (d+(z+b*v)*scale (S (S h))< -marginSize p) by (clear - B D E L U Y;nia). clear - A B D E F G H L Neg Q V Y;nia.
 - destruct (scale_div h t I) as [a A]. destruct (scale_div h (S n) ltac:(lia)) as [v V].
   assert (O:T=(a*x+b*v)*scale h) by (rewrite G,A,V;ring).
   destruct (Z_le_gt_dec (a*x+b*v) (-1));nia.
Qed.
End lin3e774_clock.

Module lin3e774_land.
Import lin3k_phi lin3s7_blk lin3e17_abs lin3e22_climb lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition good p h x :=
 digits p h x /\ 0<=x /\
 ready p h (Z.to_N x) /\ ready p h (Z.to_N (x+scale (S (S p)))).
Lemma pre_stage p x t n M T m :
 (t+n=p)%nat -> M=(S p+t)%nat -> 0<=x -> 0<=T -> T<scale (S M) ->
 1<=m -> T+scale (S (S n))*m=scale t*x+2*scale (S n) ->
 ClimbAt p (S p) (Z.to_N x) t n M (Z.to_N T).
Proof.
 intros H J X U V L E. split;[exact H|]. split;[exact J|]. split.
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact V.
 - exists (Z.to_N m),0%N. apply N2Z.inj. rewrite !N2Z.inj_add,!N2Z.inj_mul,!Z2N.id,!p4_NZ by lia. unfold scale in E. lia.
Qed.
Theorem land_before p h x t n M T :
 good p h x -> clock p x t n T -> M=(S p+t)%nat -> 0<=T ->
 exists W, Land M T W.
Proof.
 intros [(Size & Dig) [X [A B]]] C E D.
 pose proof (clock_left p h _ _ _ _ (conj Size Dig) C D) as J.
 destruct C as [P [Def R]].
 assert (U:T<scale (S M)).
 { assert (H:scale n<=scale (S M)) by (unfold scale;apply Z.pow_le_mono_r;lia).
   pose proof (scale_pos t). lia. }
 assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) M)).
 { destruct t as [|t].
   - change (T=x) in R. rewrite R,E,Nat.add_0_r. exact (conj (proj1 (proj2 (proj2 (proj2 A))))
       (proj1 (proj2 (proj2 (proj2 (proj2 A)))))).
   - destruct R as (m & L & Y).
     exact (slope_later p h (S t) n M (Z.to_N T) _ (ready_slope _ _ _ A) ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P E X D U L Y)). }
 assert (H:(Z.to_N T<p4 (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
 pose proof (landF_gen _ _ (proj1 F) H (proj2 F)) as O. rewrite Z2N.id in O by lia.
 eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Theorem lower_tail p h x t n M T :
 digits p h x -> 0<=x -> slope p h (Z.to_N (x+scale (S (S p)))) -> clock p x t n T -> M=(S p+t)%nat -> (h<=n)%nat ->
 -2*scale (S n)<=T<0 ->
 let Y:=Z.to_N (T+scale (S M)) in
 0<=T+scale (S M) /\ CL n M Y /\
 exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Proof.
 intros (Size & _) X (H & J & Sz & Mod & Dig & W) [P [Def R]] E Left [Lo Neg] Y.
 destruct t as [|r];[change (T=x) in R;(clear - Dig Mod Neg R X Y;lia)|].
 set (t:=S r) in *. destruct R as (m & L & V).
 assert (B:scale (S M)=scale t*scale (S (S p))).
 { rewrite <-scale_add. f_equal. clear - Dig E Mod t;lia. }
 assert (Q:scale (S (S (S n)))<=scale (S M)).
 { unfold scale. apply Z.pow_le_mono_r;clear -E P t;unfold t in *;lia. }
 rewrite (scaleS (S (S n))), (scaleS (S n)) in Q.
 pose proof (scale_pos (S n)) as U.
 assert (Pos:0<=T+scale (S M)) by (clear - Dig Lo Mod Neg Q U;lia).
 split;[exact Pos|].
 assert (V2:T+scale (S M)+scale (S (S n))*m=scale t*(x+scale (S (S p)))+2*scale (S n)) by (rewrite B;clear - V;nia).
 pose proof (pre_stage p (x+scale (S (S p))) t n M (T+scale (S M)) m P E ltac:(pose proof (scale_pos (S (S p)));(clear - H0 X;lia))
    Pos ltac:(clear - Neg;lia) L V2) as A.
 assert (Low:(8*4^N.of_nat n<=15*Y)%N).
 { apply N2Z.inj_le. unfold Y. rewrite !N2Z.inj_mul,Z2N.id,p4_NZ by (clear - Pos;lia).
   change (Z.of_N 8) with 8. change (Z.of_N 15) with 15. fold (scale n).
   rewrite (scaleS n) in Lo,U,Q. clear - Lo Q U;lia. }
 exact (climb_from p (S p) h h 1 _ ltac:(clear - H;lia) ltac:(clear;lia) ltac:(clear - J;lia) ltac:(clear - J;lia) ltac:(clear - Sz;lia) Mod Dig W t n M Y A Low ltac:(unfold t;(clear;lia)) Left).
Qed.
End lin3e774_land.

Module lin3e774_switch.
Import lin3r_rules lin3t_round lin3b1_jump lin3r19_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e22_aend
 lin3e29_stop lin3e772_res lin3e35_hcr lin3e774_residue.
Local Open Scope N_scope.
Definition topWord q := blkN q (LpN q-1).
Definition aim w G := (Ev w-Z.of_N (G-2))%Z.
Definition lowering (q:nat) w := (idx w+1)%N.
Definition debit q w := usedFN (FO q t1) (stOf q true (idx w)) (lowering q w).
Lemma top_ok q : (1<=q)%nat ->
 okG (topWord q) /\ length (topWord q)=q /\ idx (topWord q)=LpN q-1 /\ 1<=idx (topWord q).
Proof.
 intro H. destruct q;[lia|]. pose proof (LpN_pos q).
 unfold topWord. rewrite idx_blkN by (rewrite LpN_S;lia).
 split;[apply blk_okG;rewrite LpN_S;lia|]. rewrite blkN_length. rewrite LpN_S. split;lia.
Qed.
Lemma switch_cost q w : (1<=q)%nat -> okG w -> length w=q -> 1<=idx w ->
 let W:=topWord q in let d:=debit q w in
 (Z.of_N d=Ev w-Ev W+scale (S q))%Z /\
 3*lowering q w+cellsW W+1=cellsW w+d.
Proof.
 intros Q K L I W d.
 destruct (top_ok q Q) as (Kw & Lw & X & Iw). fold W in Kw,Lw,X,Iw.
 destruct (okG_blk w K) as (F & A & _). rewrite L in A.
 destruct (stOf_spec q true (idx w) A I) as (_ & _ & _ & R).
 assert (B:lowering q w<=stOf q true (idx w) /\
         stOf q true (idx w)-lowering q w=stOf q false (idx W)).
 { unfold stOf,offR,lowering. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
 pose proof (used_psi (FO q t1) _ _ (or_intror eq_refl) R (proj1 B)) as E.
 rewrite (proj2 B),(stOf_psi_G _ _ _ K L I),(stOf_psi_G _ _ _ Kw Lw Iw) in E.
 fold (debit q w) in E. fold d in E. pose proof (Kc_tf q) as C. rewrite p4_NZ in C. fold (scale (S q)) in C.
 split;[lia|]. pose proof (idx3 w F) as T. pose proof (idx3 W (okG_fex _ Kw)) as U.
 rewrite L in T. rewrite Lw in U. pose proof (pow4_L q) as V. fold (scale (S q)) in V.
 unfold lowering. lia.
Qed.
Theorem switch_run q w G :
 let W:=topWord q in let d:=debit q w in
 (1<=q)%nat -> okG w -> length w=q -> 1<=idx w -> 6<=G ->
 (aim w G<= -(5*Z.of_nat q+8))%Z ->
 d+6<=G /\ aim W (G-d)=(aim w G+scale (S q))%Z /\
 3*lowering q w+cellsW W+1=cellsW w+d /\
 forall l n rr,
 cfgR l n (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
 cfgR l (3*N.to_nat (lowering q w)+n) (reg false W) (tc t1 *> [S0]^^(N.to_nat (G-d)) *> rr).
Proof.
 intros W d Q K L I H Neg.
 destruct (top_ok q Q) as (Kw & Lw & X & Iw). fold W in Kw,Lw,X,Iw.
 destruct (switch_cost q w Q K L I) as [C D]. fold W d in C,D.
 assert (B:d+6<=G).
 { pose proof (cellsW_le3 W) as M. pose proof (idx3 W (okG_fex _ Kw)) as U.
   rewrite Lw in M,U. pose proof (pow4_L q) as V. fold (scale (S q)) in V.
   unfold aim in Neg. lia. }
 split;[exact B|]. split;[unfold aim;lia|]. split;[exact D|].
 intros l n rr. destruct (okG_blk w K) as (_ & A & _). rewrite L in A.
 destruct (stOf_spec q true (idx w) A I) as (_ & _ & _ & R).
 assert (J:lowering q w<=stOf q true (idx w) /\
         stOf q true (idx w)-lowering q w=stOf q false (idx W)).
 { unfold stOf,offR,lowering. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
 destruct (phi_jump_N (FO q t1) _ _ G l n rr (or_intror eq_refl) R (proj1 J) ltac:(change (d<=G);lia))
  as (m & _ & Y).
 destruct (reg_phi q true w K L I) as [A1 A2]. destruct (reg_phi q false W Kw Lw Iw) as [B1 B2].
 rewrite (proj2 J),A1,A2,B1,B2 in Y. apply multistep_evstep_iff. exists m. exact Y.
Qed.
End lin3e774_switch.

Module lin3e775_drop.
Import lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e27_merge lin3e774_residue
 lin3e774_switch lin3e35_hcr lin3e9_inv lin3e35_kap lin3e35_cst.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition childWord q := blkN q (LpN q-3).
Lemma successor_kap q : (1<=q)%nat ->
 (kapG 1 (S q)=1+kapG 2 q)%N.
Proof.
 intro H. pose proof (LpN_ge5 q H).
 exact (kapG_split q 1 1 ltac:(lia) ltac:(lia)).
Qed.
Lemma low_correction q : (1<=q)%nat ->
 Cw (S q) false= -2*Z.of_nat q-Z.of_N (kapG 3 q)-10.
Proof.
 intro H. unfold Cw,Kc,offR. cbn [isOdd levF baseF tlen tc length regN N.eqb Pos.eqb].
 rewrite psiO_gen,uE_zero,(cQ_gen q H),successor_kap by lia. lia.
Qed.
Lemma child_top q : (1<=q)%nat ->
 let w:=childWord q in
 okG w /\ length w=q /\ idx w=(LpN q-3)%N /\ (1<=idx w)%N /\
 Ev w=scale (S q)+Cw (S q) false.
Proof.
 intros H w. pose proof (LpN_ge5 q H) as B.
 assert (K:okG w) by (apply blk_okG;lia).
 assert (L:length w=q) by apply blkN_length.
 assert (I:idx w=(LpN q-3)%N) by (apply idx_blkN;lia).
 split;[exact K|]. split;[exact L|]. split;[exact I|]. split;[lia|].
 pose proof (idx3 w (okG_fex w K)) as D. rewrite L,I in D.
 rewrite low_correction by lia. unfold scale. pose proof (pow4_L q).
 change (cellsW w) with (kapG 3 q) in D. lia.
Qed.
Lemma child_entry q : (1<=q)%nat ->
 enc (phiO q (2*Lp q-2))=reg true (childWord q).
Proof.
 intro H. destruct (child_top q H) as (K & L & I & J & _).
 pose proof (proj1 (reg_phi q true _ K L J)) as E.
 rewrite (proj1 (phiFN_O _ _)),I in E. unfold stOf,offR in E.
 cbn [isOdd levF regN N.eqb Pos.eqb] in E.
 pose proof (LpN_ge5 q H). rewrite LpN_eq in *.
 replace (N.to_nat (N.of_nat (Lp q)-3+(N.of_nat (Lp q)+1))) with (2*Lp q-2)%nat in E by lia.
 exact E.
Qed.
Definition reserve q T := -T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8.
Theorem child_shift q T g : (1<=q)%nat ->
 Z.of_N g=reserve q T -> (2<=g)%N ->
 aim (childWord q) g=T+scale (S q).
Proof.
 intros H E B. destruct (child_top q H) as (_ & _ & _ & _ & D).
 rewrite low_correction in D by lia. unfold reserve in E. unfold aim. lia.
Qed.
End lin3e775_drop.

Module lin3e775_bill.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_ddj lin3e17_law lin3e17_bval
 lin3e27_merge lin3e774_residue.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition afterValue n Y := scale n*(Y+6*Z.of_N (LpN n)-6)-cK n.
Definition evenValue q n hb Y :=
 2048*scale (q+n-2)*(Z.of_nat (hdd hb)+1)+12-32*afterValue n Y.
Definition bill q n T hb Y i m :=
 let L:=(q+n+3)%nat in let E:=evenValue q n hb Y in
 (i<LpN L)%N /\
 3*Z.of_N i+Z.of_N m+3=E+Z.of_N (qK (n-1))-T-2*Z.of_nat q+8+2*Z.of_nat L /\
 psi (FE L tE) i=E-4*Z.of_nat L-8.
Lemma bill_exact q n T hb Y u b :
 NF u -> (length u+3=q+n)%nat -> okG (wEof hb u) ->
 Ev (u++[pB;pDp;pB])=afterValue n Y ->
 Z.of_N b+Z.of_N (cellsW (u++[pB;pDp;pB]))+Z.of_nat (hdd hb)=
 Z.of_N (qK (n-1))-T-2*Z.of_nat q-2 ->
 bill q n T hb Y (idx (wEof hb u)) (b+9).
Proof.
 intros N0 L K V C.
 pose proof (Ev_wE hb u N0) as A. rewrite V in A.
 replace (S (length u)) with (q+n-2)%nat in A by lia.
 assert (J:length (wEof hb u)=(q+n+3)%nat) by (rewrite wE_length;lia).
 pose proof (cells_wE hb u N0) as D.
 pose proof (idx3 _ (okG_fex _ K)) as B. rewrite J in B.
 pose proof (psiE_Ev _ _ K J) as F.
 pose proof (proj1 (proj2 (okG_blk _ K))) as I. rewrite J in I.
 unfold bill,evenValue,scale. split;[exact I|]. split;lia.
Qed.
End lin3e775_bill.

Module lin3e786_digit.
Import Individual62 lin3e9_inv lin3e35_kap lin3e38_sz lin3e772_index lin3e35_hcr lin3e38_lvl lin3e774_residue lin3e40_w3 lin3e40_l3 lin3e39_inst.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e9_unit.AP.
Lemma second_digit k x :
 let P:=PL k 2 in let h:=(k+7)%nat in let M:=scale (S (S h)) in
 (3<=k)%nat -> x mod mZ h=c3h k ->
 exists d z,startT P x=d+z*M /\ marginSize P<d /\ d+marginSize P<M /\ marginSize P<scale h.
Proof.
 intros P h M K R.
 pose proof (land3_c3z k K) as W. rewrite (AP_R _ (regPL k 2 K)) in W.
 pose proof (P3_u k K) as U. pose proof (P3_ka k K) as Size.
 fold P in W,U,Size.
 pose proof (pow4_L P) as L. fold (scale (S P)) in L,W. rewrite scaleS in L,W.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 pose proof (Z.div_mod (c3z k) (mZ h) ltac:(pose proof (mZ_pos h);lia)) as C.
 rewrite R in B. change (c3z k=mZ h*(c3z k/mZ h)+c3h k) in C.
 destruct (scale_div (S (S h)) P ltac:(unfold h;lia)) as [v E]. fold M in E.
 assert (Em:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 exists (5120*(5*Z.of_N (lK k)+2)+20),(8*v+c3z k/mZ h-x/mZ h).
 split.
 - unfold startT,chargeAt. rewrite Em in E |- *.
   replace ((8*v+c3z k/mZ h-x/mZ h)*(4*mZ h)) with
     (8*(v*(4*mZ h))+4*(mZ h*(c3z k/mZ h))-4*(mZ h*(x/mZ h))) by ring. clear - B C E L P R W h;lia.
 - pose proof (lK_Z k ltac:(lia)).
   assert (Mh:scale h=16384*4^Z.of_nat k) by (unfold h;rewrite scale_add,Z.mul_comm;reflexivity).
   unfold marginSize,M. rewrite !scaleS,Mh. lia.
Qed.
End lin3e786_digit.

Module lin3w08_pow.
Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Definition fl := (Z*Z)%type.
Definition val (f:fl) : Z := fst f*2^snd f.
Definition okf (f:fl) : Prop := 0<=fst f /\ 0<=snd f.
Definition mulF (f g:fl) : fl := (fst f*fst g,snd f+snd g).
Definition muU (f:fl) : fl := (4*fst f,snd f).
Definition muD (f:fl) : fl := if 3<=?4*fst f then (4*fst f-3,snd f) else (0,0).
Definition ltT (f:fl) (X:Z) : bool := (snd f<=?X) && (fst f<?2^(X-snd f)).
Definition geT (f:fl) (X:Z) : bool := (snd f<=?X) && (2^(X-snd f)<=?fst f).
Definition leF (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(snd g-snd f) else fst f*2^(snd f-snd g)<=?fst g.
Definition UB (x:Z) (f:fl) : Prop := okf f /\ x<=val f.
Definition LB (x:Z) (f:fl) : Prop := okf f /\ val f<=x.
Lemma p2n a : 0<=2^a. Proof. apply Z.pow_nonneg. lia. Qed.
Lemma val_n f : okf f -> 0<=val f.
Proof. intros (A & _). unfold val. apply Z.mul_nonneg_nonneg;[exact A|apply p2n]. Qed.
Lemma shift_bounds c s : 0<=c -> 0<=s -> 0<=Z.shiftr c s /\ Z.shiftr c s*2^s<=c /\ c<=(Z.shiftr c s+1)*2^s.
Proof.
 intros C S. rewrite Z.shiftr_div_pow2 by exact S.
 pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) S) as P.
 pose proof (Z.div_mod c (2^s) ltac:(lia)) as D. pose proof (Z.mod_pos_bound c (2^s) P) as M.
 pose proof (Z.div_pos c (2^s) C P) as Q.
 set (t:=2^s) in *. set (q:=c/t) in *. set (r:=c mod t) in *. clearbody t q r. nia.
Qed.
Lemma mulF_val f g : okf f -> okf g -> okf (mulF f g) /\ val (mulF f g)=val f*val g.
Proof.
 intros (A & B) (C & D). unfold mulF,okf,val. cbn [fst snd].
 split;[split;[apply Z.mul_nonneg_nonneg;assumption|lia]|]. rewrite Z.pow_add_r by assumption. ring.
Qed.
Lemma pow_xO x q : x^Zpos (xO q)=x^Zpos q*x^Zpos q.
Proof. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma pow_xI x q : x^Zpos (xI q)=x*(x^Zpos q*x^Zpos q).
Proof. rewrite <-Z.pow_add_r,<-Z.pow_succ_r by lia. f_equal. lia. Qed.
Lemma muU_ok x f : UB x f -> UB (muL x) (muU f).
Proof. intros ((A & B) & H). unfold muU,muL,UB,okf,val in *. cbn [fst snd]. split;[split;lia|]. lia. Qed.
Lemma muD_ok x f : 1<=x -> LB x f -> LB (muL x) (muD f).
Proof.
 intros X ((A & B) & H). unfold muD,muL. destruct (Z.leb_spec 3 (4*fst f)) as [L|L].
 - unfold LB,okf,val in *. cbn [fst snd]. split;[split;lia|].
   pose proof (Z.pow_pos_nonneg 2 (snd f) ltac:(lia) B) as P. nia.
 - unfold LB,okf,val. cbn [fst snd]. split;[split;lia|]. lia.
Qed.
Lemma UB_two a : 0<=a -> UB (2^a) (1,a).
Proof. intro A. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. lia. Qed.
Lemma LB_two a : 0<=a -> LB (2^a) (1,a).
Proof. intro A. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. lia. Qed.
Theorem lt_two x f X : UB x f -> ltT f X=true -> x<2^X.
Proof.
 intros ((A & B) & H) T. unfold ltT in T. apply andb_prop in T. destruct T as (T1 & T2).
 apply Z.leb_le in T1. apply Z.ltb_lt in T2. unfold val in H.
 replace (2^X) with (2^(X-snd f)*2^snd f) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 apply (Z.le_lt_trans _ _ _ H). apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|exact T2].
Qed.
Theorem ge_two x f X : LB x f -> geT f X=true -> 2^X<=x.
Proof.
 intros ((A & B) & H) T. unfold geT in T. apply andb_prop in T. destruct T as (T1 & T2).
 apply Z.leb_le in T1. apply Z.leb_le in T2. unfold val in H.
 replace (2^X) with (2^(X-snd f)*2^snd f) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact T2].
Qed.
Theorem le_bounds x y f g : UB x f -> LB y g -> leF f g=true -> x<=y.
Proof.
 intros ((A & B) & H) ((C & D) & G) T. unfold leF in T. unfold val in *.
 apply (Z.le_trans _ _ _ H). refine (Z.le_trans _ _ _ _ G).
 destruct (Z.leb_spec (snd f) (snd g)) as [L|L];apply Z.leb_le in T.
 - replace (2^snd g) with (2^(snd g-snd f)*2^snd f) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply p2n|exact T].
 - replace (2^snd f) with (2^(snd f-snd g)*2^snd g) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply p2n|exact T].
Qed.
Lemma lamT_low i : 1<=lamT i.
Proof.
 induction i as [|i IH];[cbn [lamT];unfold lam2;lia|]. cbn [lamT]. unfold lamNext,muL. nia.
Qed.
End lin3w08_pow.
