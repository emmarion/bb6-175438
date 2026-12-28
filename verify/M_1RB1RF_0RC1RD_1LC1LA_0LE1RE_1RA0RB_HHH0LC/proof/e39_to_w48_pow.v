(* 27 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle d25_to_s5_absorb e12_to_e12_place e15_to_e17_bval e22_aend_to_aend e26_to_e34_link e27_to_e38_up
 e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e93_sweep.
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
Proof. unfold kap2K, kapLv. rewrite l1_kap, lin3m3_ovf.cOvN_eq. reflexivity. Qed.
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
  intros Hm H.
  replace (c mod mm) with (c - mm * (c / mm)) by lia.
  replace (k + (l - 1) * (c - mm * (c / mm))) with (k + (l - 1) * c + (- (l - 1) * (c / mm)) * mm) by ring.
  rewrite Z_mod_plus_full. exact H.
Qed.
Theorem hres2_K ka : (3 <= ka)%nat -> (kap2K ka + (lam2 - 1) * c2K ka) mod mZ (ka + 5) = 0.
Proof.
  intro Hk. apply res_modc; [apply mZ_pos|]. apply (hres2_J ka (ka + 5) Hk). unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia.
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

Module lin3e41_tow.
Import lin3t_round lin3e9_inv lin3e20_zone lin3e27_geo lin3e34_tr lin3e15_ucls lin3e40_lvg lin3e39_inst.
Local Open Scope Z_scope.
Record ldat : Type := mkLd { dcl : ucl; dP : nat; dh : nat; dc : Z; dlam : Z; dkap : Z; dlo : Z; dM : Z; dent : bool; dk0 : nat; dD0 : Z;
                             dkc : nat; djc : nat; dkk : nat }.
Definition LvD (d : ldat) : Prop := LvG (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d).
Definition ChD (d d1 : ldat) : Prop :=
  dP d1 = Pnx (dP d) /\ dlam d1 = lamNext (dlam d) /\ dkap d1 = kapNL (dlam d) (dkap d) (dP d) /\
  (dkap d1 + (dlam d1 - 1) * dc d1) mod mZ (dh d1) = 0.
Fixpoint zoneT (ds : list ldat) (ss : list lst) (zt : list lev) : list lev :=
  match ds, ss with
  | d :: ds', s :: t => lvOf (dP d) s :: zoneT ds' t zt
  | _, _ => zt
  end.
End lin3e41_tow.

Module lin3e41_inv.
Import lin3e20_zone lin3e27_geo lin3e35_kap lin3e15_inst lin3e41_tow.
Local Open Scope Z_scope.
Section L2T.
Variable (ka:nat).
Variables (h2 : nat) (c2 kap2 lo2 M2 : Z) (ent : bool) (k02 : nat) (D02 : Z).
Variables kc0 jc kk : nat.
Definition d2T : ldat := mkLd ucfz (Pnx (PK ka)) h2 c2 lam2 kap2 lo2 M2 ent k02 D02 kc0 jc kk.
End L2T.
End lin3e41_inv.

Module lin3e255_tick.
Import lin3e41_tow lin3e41_inv lin3e38_fin lin3e38_k2.
Local Open Scope nat_scope.
Definition root ka a b c :=
 d2T ka (ka+5) (c2K ka) (kap2K ka) (lo2K ka) (M2K ka) false (ka+5) (D02K ka) a b c.
Lemma root_ok ka a b c : 3<=ka -> LvD (root ka a b c).
Proof. intro K. exact (lvg2_K ka K). Qed.
End lin3e255_tick.

Module lin3e257_exit.
Import lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition exitR l k r n :=
 ((muL l ^ Z.of_nat n * vL l k r / l ^ Z.of_nat n)-k)/(l-1).
Lemma exact_quotient a b c : b<>0 -> b*c=a -> a/b=c.
Proof. intros H <-. rewrite Z.mul_comm,Z.div_mul by assumption. reflexivity. Qed.
End lin3e257_exit.

Module lin3e276_trail.
Import lin3t_round lin3e9_unit lin3e34_tr.
Local Open Scope Z_scope.
Definition left_labels P rs r s n Bs :=
 map Z.of_N (rev Bs)=Z.of_N (6+3*s+n)::
 map (fun x=>KR P+6-3*x) (removelast (newL P r rs)).
End lin3e276_trail.

Module lin3e267_law.
Import lin3e35_hcr lin3e38_sz lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_wok lin3e38_lvl lin3e39_inst.
Local Open Scope N_scope. Local Open Scope Z_scope.
Fixpoint target ka (j:nat) : Z :=
 match j with
 | O => 1280*(5*Z.of_N (lK ka)+2)
 | S i => 10*target ka i+40
 end.
Lemma sizes_grow ka i : (PL ka 2<=PL ka (S (S i)))%nat.
Proof.
 induction i as [|i IH];[apply Nat.le_refl|].
 change (PL ka (S (S (S i)))) with (Pnx (PL ka (S (S i)))). unfold Pnx. lia.
Qed.
Lemma window_multiple ka h i :
 (3<=ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, 4^Z.of_nat (S (PL ka (S (S i))))=q*mZ h.
Proof.
 intros K H. unfold mZ.
 destruct (pow_divide ka K 4 (Z.of_nat (S h)) (Z.of_nat (S (PL ka (S (S i)))))
   ltac:(pose proof (sizes_grow ka i);lia)) as [q E]. exists q. exact E.
Qed.
Local Opaque PL AP c3z cT lK mZ.
Theorem small_target ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, yT ka (S i)=target ka i+q*mZ h.
Proof.
 intros K J H. induction i as [|i [q E]].
 - destruct (c3_form ka h K J) as [u U]. pose proof (land3_c3z ka K) as L.
   destruct (window_multiple ka h 0 K H) as [w W].
   change (4^Z.of_nat (S (PL ka 2))=w*mZ h) in W.
   exists (2*w-u). unfold yT. rewrite U. rewrite W in L.
   change (AP (PL ka 2)-(c3z ka-3)=2*(w*mZ h)+target ka 0) in L.
   rewrite Z.mul_sub_distr_r,<-Z.mul_assoc,(Z.mul_comm u). lia.
 - destruct (yT_next ka K (S i)) as [a B].
   destruct (window_multiple ka h i K H) as [w W].
   rewrite W,E in B. exists (10*q+w*a).
   rewrite B. cbn [target]. ring.
Qed.
Definition residue ka h i := cT ka (S i) mod mZ h.
Theorem small_residue ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, AP (PL ka (S (S i))) - (residue ka h i-3) = target ka i+q*mZ h.
Proof.
 intros K J H. destruct (small_target ka h i K J H) as [q E].
 unfold yT in E. unfold residue. pose proof (mZ_pos h).
 exists (q+cT ka (S i)/mZ h). rewrite Z.mul_add_distr_r,(Z.mul_comm (_ / _)). lia.
Qed.
(* Remove the whole powers of four in AP once, at window width h. *)
Theorem target_read ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 let P:=PL ka (S (S i)) in let c:=residue ka h i in
 exists q, 3*Z.of_nat P+9+c+target ka i=mZ h*q.
Proof.
 intros K J H P c.
 destruct (small_residue ka h i K J H) as [w E].
 rewrite (lin3e38_sz.AP_R _ (regPL _ _ K)) in E.
 destruct (window_multiple ka h i K H) as [v V].
 pose proof (pow4_L P) as Pow. fold P in V,E. fold c in E. rewrite V in Pow.
 exists (2*v-w). rewrite Z.mul_sub_distr_l,(Z.mul_comm (mZ h) (2*v)),(Z.mul_comm (mZ h) w).
 rewrite <-Z.mul_assoc. lia.
Qed.
End lin3e267_law.

Module lin3e40_w3.
Import lin3k_phi lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc lin3e38_sz
 lin3e38_k2 lin3e38_lvl lin3e38_win lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_inst.
Local Open Scope N_scope.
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
Lemma P3_u : 3 * Z.of_nat P3 = 736 * 4 ^ Z.of_nat ka - 136.
Proof. pose proof (lin3e38_k2.P_u ka Hk) as E. unfold P3. cbn [PL]. unfold Pnx. lia. Qed.
Lemma P3_ka : (64 * ka + 520 <= P3)%nat.
Proof. pose proof (P_ka ka Hk). unfold P3. cbn [PL]. unfold Pnx. lia. Qed.
Lemma c3z3 : 3 * c3z ka = - 8608 * 4 ^ Z.of_nat ka - 899.
Proof. pose proof (lK_Z ka ltac:(lia)) as E. unfold c3z. lia. Qed.
Lemma c3K_m4 : c3K ka h mod 4 = 3.
Proof.
  unfold c3K. rewrite mod_mZ_4. pose proof u_v as Eu.
  assert (E4 : c3z ka = 3 + (- 2869 * Z.of_N v - Z.of_N (lK ka) / 4 - 76) * 4).
  { pose proof (lK_Z ka ltac:(lia)) as EL. unfold c3z. rewrite Eu in *.
    lia. }
  rewrite E4, Z.mod_add by lia. reflexivity.
Qed.
Lemma paired3 :
 WokG (AP P3) (ucz3 lin3k_phi.pA) P3 h (c3K ka h)=true /\
 mwin false P3 h h (Z.to_N ((12*Z.of_nat P3+16+4*c3K ka h) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 pose proof P3_ka as S3. pose proof P3_u as E.
 refine (paired (ucz3 lin3k_phi.pA) [pB;pD] [] [lin3k_phi.pA;pD;pD;pC;pC]
                25600 1280 5180 k P3 h (c3K ka h) _ _ HR3 _ _ _ c3K_m4 _ _).
 - repeat split;repeat constructor.
 - change (h=2+2+k+4)%nat. unfold h,k. lia.
 - unfold h. lia.
 - unfold h. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 7) with 16384. lia.
 - exact (fun u l s l' s' => WokG_word (ucz3 lin3k_phi.pA) P3 h _ u l s l' s' ltac:(unfold h;lia) c3K_m4).
 - exists (-3*(c3z ka/mZ h)).
   change (uD (ucz3 lin3k_phi.pA)) with 0. change (Z.of_N 25600) with 25600. change (Z.of_N 1280) with 1280.
   pose proof c3z3. pose proof u_v. unfold c3K. rewrite Z.mod_eq by (pose proof (mZ_pos h);lia).
   rewrite Z.mul_assoc,(Z.mul_comm (mZ h) (-3)),<-Z.mul_assoc. lia.
Qed.
Theorem wokG3_K : WokG (AP P3) (ucz3 lin3k_phi.pA) P3 h (c3K ka h) = true.
Proof. exact (proj1 paired3). Qed.
Theorem mwin3_K : mwin false P3 h h (Z.to_N ((12 * Z.of_nat P3 + 16 + 4 * c3K ka h) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof. exact (proj2 paired3). Qed.
End K3w.
End lin3e40_w3.

Module lin3e40_w4.
Import lin3e267_law lin3k_phi lin3e9_unit lin3e9_inv lin3e19_can lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc
 lin3e38_sz lin3e27_geo lin3e38_lvl lin3e38_win lin3e15_ucls lin3e15_cross lin3e39_inst lin3e39_ncfz lin3e40_lvg lin3e40_reg lin3e40_w3 lin3e40_x.
Local Open Scope N_scope.
Lemma okGS_A v l s : okGS v = Some (l, s) -> 1 <= s -> okGS (lin3k_phi.pA :: v) = Some (4 * l + 1, s - 1).
Proof. intros H Hs. cbn [okGS]. rewrite H. cbn [okG1]. destruct (N.leb_spec 1 s); [reflexivity|lia]. Qed.
Lemma okGS_C v l s : okGS v = Some (l, s) -> okGS (pC :: v) = Some (4 * l + 1, s + 2 * l).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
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
Lemma P4_u : 3 * Z.of_nat P4 = 2944 * 4 ^ Z.of_nat ka - 520.
Proof. pose proof (P3_u ka Hk) as E. unfold P4. change (PL ka 3) with (Pnx (PL ka 2)). unfold Pnx. lia. Qed.
Lemma P4_ka : (256 * ka + 2088 <= P4)%nat.
Proof. pose proof (P3_ka ka Hk). unfold P4. change (PL ka 3) with (Pnx (PL ka 2)). unfold Pnx. lia. Qed.
Let Hj : (2 * S h <= PbK ka)%nat. Proof. unfold h, PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma c4h_m4 : c4h mod 4 = 3.
Proof. unfold c4h. rewrite mod_mZ_4. exact (cT_mod4 ka Hk 2). Qed.
Lemma paired4 :
 WokG (AP P4) ucb3 P4 h c4h=true /\
 mwin false P4 h h (Z.to_N ((12*Z.of_nat P4+16+4*c4h) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 pose proof P4_ka as S4. pose proof P4_u as E.
 refine (paired ucb3 [pC;pC;pD;lin3k_phi.pA] [pB;pC;pB;pD;pB] [pB;pC;pB;pD;pB;lin3k_phi.pA;pC]
                4096000 12920 51740 k P4 h c4h _ _ HR4 _ _ _ c4h_m4 _ _).
 - repeat split;repeat constructor.
 - change (h=2+4+k+6)%nat. unfold h,k. lia.
 - unfold h. lia.
 - unfold h. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 9) with 262144. lia.
 - exact (fun u l s l' s' => WokG_word ucb3 P4 h _ u l s l' s' ltac:(unfold h;lia) c4h_m4).
 - destruct (target_read ka h 1 Hk Hj ltac:(unfold h;pose proof (P3_ka ka Hk);lia)) as [q Q].
   change (3*Z.of_nat P4+9+c4h+target ka 1=mZ h*q) in Q.
   exists (3*q). rewrite (Z.mul_comm 3 q),Z.mul_assoc,<-Q.
   change (uD ucb3) with 0. change (Z.of_N 4096000) with 4096000. change (Z.of_N 12920) with 12920.
   pose proof (lK_Z ka ltac:(lia)). pose proof u_v. cbn [target]. lia.
Qed.
Theorem wokG4_K : WokG (AP P4) ucb3 P4 h c4h = true.
Proof. exact (proj1 paired4). Qed.
Theorem mwin4_K : mwin false P4 h h (Z.to_N ((12 * Z.of_nat P4 + 16 + 4 * c4h) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof. exact (proj2 paired4). Qed.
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

Module lin3e41_fin.
Import lin3k_phi lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e15_inst lin3e40_lvg lin3e39_inst lin3e38_lvl lin3e39_ncfz lin3e40_l3 lin3e40_w4
 lin3e41_tow.
Local Open Scope Z_scope.
Lemma lamT_S i : lamT (S i) = lamNext (lamT i). Proof. reflexivity. Qed.
Lemma kapT_S ka i : kapT ka (S i) = kapLv (lamT i) (kapT ka i) (PL ka (S i)). Proof. reflexivity. Qed.
Lemma PL_S ka i : PL ka (S i) = Pnx (PL ka i). Proof. reflexivity. Qed.
Theorem hresT ka j i : (3 <= ka)%nat -> (2 * S j <= PbK ka)%nat ->
  (kapNL (lamT i) (kapT ka i) (PL ka (S i)) + (lamNext (lamT i) - 1) * (cT ka (S i) mod mZ j)) mod mZ j = 0.
Proof.
  intros Hk Hj. pose proof (res_tower ka j (S i) Hk Hj) as H. rewrite kapT_S, lamT_S, kapLv_unf in H.
  apply res_modc; [apply mZ_pos|exact H].
Qed.
Lemma lam3_T : lam3 = lamT 1. Proof. reflexivity. Qed.
Lemma kap3K_T ka : kap3K ka = kapT ka 1. Proof. reflexivity. Qed.
Lemma lvg3_T ka : (3 <= ka)%nat ->
  LvG (ucz3 lin3k_phi.pA) (PL ka 2) (ka + 7) (c3h ka) (lamT 1) (kapT ka 1) (lo3K ka) (M3K ka) false (ka + 7) (D03K ka).
Proof. intro Hk. pose proof (lvg3_K ka Hk) as H. rewrite lam3_T, kap3K_T in H. exact H. Qed.
Lemma Hj9 ka : (3 <= ka)%nat -> (2 * S (ka + 9) <= PbK ka)%nat.
Proof. intro Hk. unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma c4h_eq ka : c4h ka = cT ka 2 mod mZ (ka + 9). Proof. reflexivity. Qed.
Definition d3K (ka kc jc kk : nat) : ldat :=
  mkLd (ucz3 lin3k_phi.pA) (PL ka 2) (ka + 7) (c3h ka) (lamT 1) (kapT ka 1) (lo3K ka) (M3K ka) false (ka + 7) (D03K ka) kc jc kk.
Definition d4K (ka kc jc kk : nat) : ldat :=
  mkLd ucb3 (PL ka 3) (ka + 9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false (ka + 9) (D04K ka) kc jc kk.
Lemma hres3_T ka : (3 <= ka)%nat -> (kapT ka 1 + (lamT 1 - 1) * c3h ka) mod mZ (ka + 7) = 0.
Proof. intro Hk. pose proof (hres3_h ka Hk) as H. rewrite lam3_T, kap3K_T in H. exact H. Qed.
Lemma hres4_T ka : (3 <= ka)%nat -> (kapT ka 2 + (lamT 2 - 1) * c4h ka) mod mZ (ka + 9) = 0.
Proof. intro Hk. rewrite c4h_eq. apply res_modc; [apply mZ_pos|]. exact (res_tower ka (ka + 9) 2 Hk (Hj9 ka Hk)). Qed.
Lemma ch34_K ka kc3 jc3 kk3 kc4 jc4 kk4 : (3 <= ka)%nat -> ChD (d3K ka kc3 jc3 kk3) (d4K ka kc4 jc4 kk4).
Proof.
  intro Hk. unfold ChD, d3K, d4K. cbn [dP dlam dkap dc dh].
  split; [reflexivity|]. split; [exact (lamT_S 1)|]. split; [|exact (hres4_T ka Hk)].
  rewrite <- kapLv_unf. exact (kapT_S ka 1).
Qed.
End lin3e41_fin.

Module lin3e504_age.
Import Znumtheory Zpow_facts lin3e9_inv lin3e27_geo lin3e38_k2 lin3e39_inst.
Local Open Scope Z_scope.
Definition aged ka j x :=
 Nat.iter j (fun r=>muL lam2*r+4*kap2K ka) x.
Lemma aged_step ka x :
 (3<=ka)%nat ->
 ((muL lam2*x+4*kap2K ka) mod mZ (ka+5)=c2K ka <->
  x mod mZ (ka+5)=c2K ka).
Proof.
 intro K. set (M:=mZ (ka+5)). set (c:=c2K ka).
 assert (G:rel_prime M (muL lam2)).
 { unfold M,mZ. apply rel_prime_sym. apply rel_prime_Zpower_r; [lia|].
   apply Zgcd_1_rel_prime. reflexivity. }
 assert (H:M<>0) by (pose proof (mZ_pos (ka+5));unfold M;lia).
 assert (R:c mod M=c) by (unfold c,c2K,M;apply Z.mod_mod;exact H).
 pose proof (hres2_K ka K) as V. fold M c in V.
 apply Z.mod_divide in V;[|exact H]. destruct V as [t E].
 assert (F:muL lam2*x+4*kap2K ka=muL lam2*(x-c)+c+4*t*M)
   by (unfold muL;lia).
 rewrite F,Z.mod_add by exact H. split.
 - intro W.
   assert (U:(M | muL lam2*(x-c))).
   { pose proof (Z.div_mod (muL lam2*(x-c)+c) M H) as T.
     exists ((muL lam2*(x-c)+c)/M). rewrite W in T. lia. }
   apply (Gauss M (muL lam2)) in U;[|exact G].
   destruct U as [z B]. replace x with (c+z*M) by lia. rewrite Z.mod_add by exact H. exact R.
 - intro W. pose proof (Z.div_mod x M H) as T. rewrite W in T.
   replace (muL lam2*(x-c)+c) with (c+(muL lam2*(x/M))*M)
    by (replace (x-c) with (M*(x/M)) by lia;ring).
   rewrite Z.mod_add by exact H. exact R.
Qed.
Lemma aged_class ka j x :
 (3<=ka)%nat ->
 (aged ka j x mod mZ (ka+5)=c2K ka <-> x mod mZ (ka+5)=c2K ka).
Proof.
 intro K. induction j as [|j IH];[reflexivity|].
 change ((muL lam2*aged ka j x+4*kap2K ka) mod mZ (ka+5)=c2K ka <-> x mod mZ (ka+5)=c2K ka).
 rewrite aged_step by exact K. exact IH.
Qed.
Lemma age_law l k x : vL l k (muL l*x+4*k)=muL l*vL l k x.
Proof. unfold vL,muL. ring. Qed.
Lemma aged_mass ka j x :
 vL lam2 (kap2K ka) (aged ka j x) = muL lam2 ^ Z.of_nat j * vL lam2 (kap2K ka) x.
Proof.
 induction j as [|j IH];[change (vL lam2 (kap2K ka) x = 1 * vL lam2 (kap2K ka) x);ring|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (aged ka (S j) x) with (muL lam2*aged ka j x+4*kap2K ka) by reflexivity.
 rewrite <-Z.mul_assoc,<-IH. apply age_law.
Qed.
End lin3e504_age.

Module lin3e269_low.
Import lin3e9_inv lin3e35_kap lin3e267_law.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition shape (a d:Z) :=
 (a=1 /\ d=0) \/ (a=4 /\ d=8) \/ (a=4 /\ d=20) \/ (a=16 /\ d=80).
Theorem target_low ka i : (3<=i)%nat ->
 exists q r, target ka i=1024*q+r /\
   (r=344 \/ r=408 \/ r=24 \/ r=280 \/ r=792).
Proof.
 intro H. induction H as [|i H [q [r [E R]]]].
 - exists (1250*(5*Z.of_N (lK ka)+2)+4),344. cbn [target]. split;[ring|auto].
 - cbn [target]. rewrite E.
   destruct R as [-> | [-> | [-> | [-> | ->]]]].
   + exists (10*q+3),408. split;[ring|auto].
   + exists (10*q+4),24. split;[ring|auto].
   + exists (10*q),280. split;[ring|auto].
   + exists (10*q+2),792. split;[ring|auto].
   + exists (10*q+7),792. split;[ring|auto].
Qed.
Lemma target_suffix ka i : (3<=i)%nat ->
 exists q, target ka i=64*q+24.
Proof.
 intro H. destruct (target_low ka i H) as [q [r [U E]]].
 destruct E as [-> | [-> | [-> | [-> | ->]]]];
  [exists (16*q+5)|exists (16*q+6)|exists (16*q)|exists (16*q+4)|exists (16*q+12)];lia.
Qed.
Lemma width_div j h : (j<=h)%nat -> exists k, mZ h=k*mZ j.
Proof.
 intro H. unfold mZ. exists (4^(Z.of_nat (S h)-Z.of_nat (S j))).
 rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Definition clearance (x:Z) j :=
 forall n, x<n*mZ j -> x+4*Z.of_nat j+4<=n*mZ j.
Local Opaque target.
Lemma low_clear ka i a d j :
 (3<=i)%nat -> shape a d -> (1<=j<=56)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros I0 W [L U] n H.
 destruct (le_dec 4 j) as [J|J].
 - destruct (width_div 4 j J) as [k K]. change (mZ 4) with 1024 in K.
   rewrite K,Z.mul_assoc in H |- *.
   destruct (target_low ka i I0) as [q [r [B R]]].
   destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
    destruct R as [-> | [-> | [-> | [-> | ->]]]];lia.
 - destruct (target_suffix ka i I0) as [q E].
   assert (j=1%nat \/ j=2%nat \/ j=3%nat) by lia.
   destruct H0 as [-> | [-> | ->]];
    [change (mZ 1) with 16 in *|change (mZ 2) with 64 in *|change (mZ 3) with 256 in *];
    destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];lia.
Qed.
End lin3e269_low.

Module lin3e269_suffix.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e38_win lin3e40_w3 lin3e40_w4 lin3e269_low.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Definition safe (w:list ps) :=
 Tv w+4*N.of_nat (length w)+4<=4^N.of_nat (S (length w)).
Definition strong w s :=
 4^N.of_nat (S (length w)) <= 3*s+Tv w+4*N.of_nat (length w)+4.
Lemma safe_prepend x w s :
 nfz x=true -> safe (x::w) ->
 okGS w=Some (LpN (length w),s) -> strong w s ->
 exists t, okGS (x::w)=Some (LpN (length (x::w)),t) /\ strong (x::w) t.
Proof.
 unfold safe,strong. cbn [length Tv].
 rewrite (lin3s7_blk.pow4_S (S (length w))), LpN_S.
 intros F H E B. pose proof (pow4_Lp (length w)) as U.
 destruct x;try discriminate F;cbn [tdg] in H |- *.
 all: first [pose proof (okGS_D _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_C _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_B _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_A _ _ _ E ltac:(lia)) as C; eexists;split;[exact C|lia]].
Qed.
Lemma clear_low X j :
 clearance (Z.of_N X) j -> safe (lowW X j).
Proof.
 intro C. unfold safe. rewrite lin3r20_jumpc.lowW_length.
 pose proof (Tv_lowW X j) as T.
 pose proof (mZ_pos j) as P.
 set (m:=mZ j) in *. set (x:=Z.of_N X) in *.
 pose proof (Z.div_mod x m ltac:(lia)) as D.
 rewrite Z.mul_comm in D. specialize (C (x/m+1)%Z).
 fold m in C. rewrite Z.mul_add_distr_r in C. specialize (C ltac:(lia)).
 pose proof (f_equal Z.of_N T) as B.
 rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z in B.
 change (Z.of_N 4) with 4%Z in B.
 fold x in B. change (4^Z.of_nat (S j))%Z with m in B.
 assert (E:Z.of_N (4^N.of_nat (S j))=m).
 { rewrite N2Z.inj_pow,nat_N_Z. reflexivity. }
 lia.
Qed.
Lemma safe_word X h :
 (forall j, (1<=j<=h)%nat -> clearance (Z.of_N X) j) ->
 exists s, okGS (lowW X h)=Some (LpN h,s) /\ strong (lowW X h) s.
Proof.
 induction h as [|h IH];intro C.
 - exists 0. split;[reflexivity|apply N.le_refl].
 - destruct (IH ltac:(intros;apply C;lia)) as (s & E & B).
   pose proof (clear_low X (S h) (C (S h) ltac:(lia))) as H.
   pose proof (NF_lowW X (S h)) as F.
   replace (LpN h) with (LpN (length (lowW X h))) in E by (rewrite lin3r20_jumpc.lowW_length;reflexivity).
   replace (LpN (S h)) with (LpN (length (lowW X (S h)))) by (rewrite lin3r20_jumpc.lowW_length;reflexivity).
   cbn [lowW] in F,H |- *. inversion F;subst.
   eapply safe_prepend;[eassumption|exact H|exact E|exact B].
Qed.
Lemma ordinary_tests w : NF w -> okS w=okGS w.
Proof.
 induction w as [|x w IH];intro F;[reflexivity|].
 inversion F;subst. cbn [okS okGS]. rewrite IH by assumption.
 destruct (okGS w) as [[l s]|];destruct x;try reflexivity;discriminate.
Qed.
End lin3e269_suffix.

Module lin3e269_middle.
Import lin3e9_inv lin3e35_hcr lin3e267_law lin3e269_low.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition powZ (b:Z) (n:nat) := b^Z.of_nat n.
Lemma powZ_S b i : powZ b (S i)=b*powZ b i.
Proof. unfold powZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma powZ_plus b i j : powZ b (i+j)=powZ b i*powZ b j.
Proof. unfold powZ. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Theorem target_value ka i : (3<=ka)%nat ->
 9*target ka i+40=powZ 10 i*(19200*powZ 4 ka+3880).
Proof.
 intro K. induction i as [|i E].
 - change (powZ 10 0) with 1. unfold powZ. rewrite lK_Z by lia. cbn [target]. ring.
 - rewrite powZ_S. cbn [target]. lia.
Qed.
Lemma two_divides ka i k : (3<=ka)%nat -> (k<=i)%nat ->
 exists r, 9*target ka i+40=r*powZ 2 (k+3).
Proof.
 intros K L. rewrite target_value by exact K.
 assert (B:powZ 10 i=powZ 2 k*(powZ 5 k*powZ 10 (i-k))).
 { replace (powZ 10 i) with (powZ 10 (k+(i-k))) by (f_equal;lia).
   rewrite powZ_plus. unfold powZ. change 10 with (2*5) at 1.
   rewrite Z.pow_mul_l. ring. }
 exists (powZ 5 k*powZ 10 (i-k)*(2400*powZ 4 ka+485)).
 rewrite B,powZ_plus. change (powZ 2 3) with 8. ring.
Qed.
Lemma mod_two k j : (1<=k<=j)%nat ->
 exists r, mZ j=r*powZ 2 (k+3).
Proof.
 intro K. exists (powZ 2 (2*S j-(k+3))).
 rewrite <-powZ_plus. replace (2*S j-(k+3)+(k+3))%nat with (2*S j)%nat by lia.
 unfold mZ,powZ. rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma middle_bound k : (8<=k)%nat ->
 9*(16*Z.of_nat k+84)+88<=powZ 2 (k+3).
Proof.
 intro K. induction K as [|k K IH].
 - change (powZ 2 (8+3)) with 2048. lia.
 - change (powZ 2 (S k+3)) with (powZ 2 (S (k+3))). rewrite powZ_S. lia.
Qed.
Lemma diff_large a d x v r :
 shape a d -> 0<x -> 88<v ->
 9*x-(40*a-9*d)=r*v -> v<=9*x+88.
Proof.
 intros W X B E. destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
 destruct (Z.lt_trichotomy r 0) as [L|[L|L]];nia.
Qed.
Local Opaque target powZ mZ.
Lemma middle_clear ka i a d j :
 (3<=ka)%nat -> shape a d -> (56<j<=4*i+20)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (k:=Nat.min i j).
 destruct (two_divides ka i k K ltac:(lia)) as [s E].
 destruct (mod_two k j ltac:(lia)) as [r R].
 pose proof (middle_bound k ltac:(lia)) as M.
 assert (V:powZ 2 (k+3)<=9*(n*mZ j-(a*target ka i+d))+88).
 { apply (diff_large a d _ _ (9*n*r-a*s) W);[lia|lia|].
   rewrite R. replace ((9*n*r-a*s)*powZ 2 (k+3)) with
     (9*n*(r*powZ 2 (k+3))-a*(s*powZ 2 (k+3))) by ring.
   rewrite <-E. ring. }
 lia.
Qed.
End lin3e269_middle.

Module lin3e270_range.
Import lin3e20_zone lin3e35_hcr lin3e38_lvl lin3e40_w3 lin3e41_fin lin3e267_law lin3e269_low lin3e269_middle.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition span ka i := (ka+2*i+7)%nat.
Definition sizeAt ka i := PL ka (S (S i)).
Definition room P h T :=
 (2*h+h+2<=P)%nat /\ 8*Z.of_nat P+11<=powZ 4 h /\
 24<=T /\ 4*T+20<powZ 4 h.
Local Opaque PL.
Theorem in_range ka i : (3<=ka)%nat ->
 room (sizeAt ka i) (span ka i) (target ka i).
Proof.
 intro K. unfold room. induction i as [|i IH].
 - pose proof (P3_ka ka K) as U. pose proof (P3_u ka K) as V.
   pose proof (lK_Z ka ltac:(lia)) as E.
   change (sizeAt ka 0) with (PL ka 2).
   unfold span. replace (ka+2*0+7)%nat with (ka+7)%nat by lia.
   rewrite powZ_plus. change (powZ 4 7) with 16384. unfold powZ. cbn [target]. lia.
 - change (sizeAt ka (S i)) with (PL ka (S (S (S i)))).
   rewrite (PL_S ka (S (S i))). fold (sizeAt ka i). unfold Pnx.
   replace (span ka (S i)) with (S (S (span ka i))) by (unfold span;lia).
   rewrite !powZ_S. cbn [target]. lia.
Qed.
Lemma powN h : Z.of_N (4^N.of_nat h)=powZ 4 h.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma room_nat P h T X :
 room P h T -> Z.of_N X=T ->
 (2*h+h+2<=P)%nat /\ (8*N.of_nat P+11<=4^N.of_nat h)%N /\
 (24<=X)%N /\ (4*X+20<4^N.of_nat h)%N.
Proof. intros (D & E & F & G) X0. pose proof (powN h). lia. Qed.
Lemma suffix_nat ka i X :
 (3<=i)%nat -> Z.of_N X=target ka i ->
 (X mod 4=0 /\ (X/4) mod 4=2)%N.
Proof.
 intros L E. destruct (target_suffix ka i L) as (q & R).
 assert (X=(8+(1+4*Z.to_N q)*16)%N) by lia.
 split.
 - replace X with ((2+(1+4*Z.to_N q)*4)*4)%N by lia.
   apply N.Div0.mod_mul.
 - replace X with ((2+(1+4*Z.to_N q)*4)*4)%N by lia.
   rewrite N.div_mul by lia. rewrite N.Div0.mod_add. reflexivity.
Qed.
End lin3e270_range.

Module lin3e269_high.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma powZ_pos b i : 0<b -> 0<powZ b i.
Proof. intro H. apply Z.pow_pos_nonneg;lia. Qed.
Lemma powZ_div b j k : (k<=j)%nat ->
 exists r, powZ b j=r*powZ b k.
Proof.
 intro H. exists (powZ b (j-k)). rewrite <-powZ_plus.
 replace (j-k+k)%nat with j by lia. reflexivity.
Qed.
Lemma wide_base i :
 62080*powZ 10 i+88+36*(4*Z.of_nat i+22)<=powZ 4 (2*i+13).
Proof.
 induction i as [|i E].
 - change (62960<=67108864). lia.
 - replace (2*S i+13)%nat with (S (S (2*i+13))) by lia.
   rewrite !powZ_S. pose proof (powZ_pos 10 i ltac:(lia)). lia.
Qed.
Lemma wide_bound i j : (4*i+20<j)%nat ->
 62080*powZ 10 i+88+36*(Z.of_nat j+1)<=powZ 4 (j-(2*i+8)).
Proof.
 intro H. induction H as [|j H E].
 - replace (S (4*i+20)-(2*i+8))%nat with (2*i+13)%nat by lia.
   pose proof (wide_base i). lia.
 - replace (S j-(2*i+8))%nat with (S (j-(2*i+8))) by lia.
   rewrite powZ_S. pose proof (powZ_pos 10 i ltac:(lia)). lia.
Qed.
Lemma scale_positive u v : 0<v -> 0<u*v -> v<=u*v.
Proof. intros. destruct (Z_lt_ge_dec u 1);nia. Qed.
Local Opaque target powZ.
Lemma wide_clear ka i a d j :
 (3<=ka)%nat -> shape a d -> (4*i+20<j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (e:=(j-(2*i+8))%nat).
 destruct (powZ_div 4 ka e ltac:(unfold e;lia)) as [r R].
 destruct (powZ_div 4 (S j) e ltac:(unfold e;lia)) as [q B].
 change (mZ j=q*powZ 4 e) in B.
 pose proof (target_value ka i K) as D.
 set (x:=n*mZ j-(a*target ka i+d)).
 set (t:=9*n*q-19200*a*powZ 10 i*r).
 pose proof (powZ_pos 10 i ltac:(lia)) as P.
 pose proof (wide_bound i j L) as Y. fold e in Y.
 assert (A:0<t*powZ 4 e /\ t*powZ 4 e<=9*x+62080*powZ 10 i+88).
 { destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold x in *;lia. }
 pose proof (scale_positive t _ (powZ_pos 4 e ltac:(lia)) (proj1 A)) as Z0.
 unfold x in *. lia.
Qed.
Theorem all_clear ka i a d j :
 (3<=ka)%nat -> (3<=i)%nat -> shape a d -> (1<=j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K I0 W H.
 destruct (le_dec j 56) as [J|J];[exact (low_clear ka i a d j I0 W ltac:(lia))|].
 destruct (le_dec j (4*i+20)) as [B|B].
 - exact (middle_clear ka i a d j K W ltac:(lia)).
 - exact (wide_clear ka i a d j K W ltac:(lia)).
Qed.
End lin3e269_high.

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

Module lin3e267_landing.
Import lin3k_phi lin3e9_unit lin3e9_inv lin3e19_can lin3e20_zone lin3e22_climb lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc lin3e38_sz lin3e38_lvl
 lin3e15_cross lin3e39_inst lin3e40_w3 lin3e40_x lin3e40_w4 lin3e38_win lin3e28_merge lin3e267_law.
Local Open Scope N_scope. Local Open Scope Z_scope.
Section Fifth.
Variable ka:nat.
Hypothesis Hk : (3<=ka)%nat.
Let P5:=PL ka 4.
Let k:=(ka-3)%nat.
Let v:=p4 k.
Let h:=(ka+11)%nat.
Let HR5 : RegSz P5. Proof. exact (regPL ka 4 Hk). Qed.
Let scale5 : 4^Z.of_nat ka=64*Z.of_N v.
Proof.
 unfold v. rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
 replace (Z.of_nat ka) with (3+Z.of_nat k) by (unfold k;lia).
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Definition c5h := residue ka h 2.
Lemma P5_u : 3*Z.of_nat P5=11776*4^Z.of_nat ka-2056.
Proof.
 pose proof (P4_u ka Hk).
 unfold P5. change (PL ka 4) with (Pnx (PL ka 3)). unfold Pnx. lia.
Qed.
Lemma P5_ka : (1024*ka+(4*2088+8)<=P5)%nat.
Proof. pose proof (P4_ka ka Hk). unfold P5. change (PL ka 4) with (Pnx (PL ka 3)). unfold Pnx. lia. Qed.
Lemma bound5 : (2*S h<=PbK ka)%nat.
Proof. unfold h,PbK,P0K,lK. pose proof (LpN_lin (ka-1)). lia. Qed.
Lemma c5h_m4 : c5h mod 4=3.
Proof. unfold c5h,residue. rewrite mod_mZ_4. exact (cT_mod4 ka Hk 3). Qed.
Local Opaque PL AP residue.
Lemma paired5 :
 WokG (AP P5) ucf3A P5 h c5h=true /\
 mwin false P5 h h (Z.to_N ((12*Z.of_nat P5+16+4*c5h) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 pose proof P5_ka as S5. pose proof P5_u as E.
 refine (paired ucf3A [pD;lin3k_phi.pA;pC;pD;pD] [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC]
               [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC]
               40960000 129368 517340 k P5 h c5h _ _ HR5 _ _ _ c5h_m4 _ _).
 - repeat split;repeat constructor.
 - change (h=2+5+k+7)%nat. unfold h,k. lia.
 - unfold h. lia.
 - unfold h. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 11) with 4194304. lia.
 - exact (fun u l s l' s' => WokG_word ucf3A P5 h _ u l s l' s' ltac:(unfold h;lia) c5h_m4).
 - destruct (target_read ka h 2 Hk bound5 ltac:(unfold h;pose proof (P3_ka ka Hk);lia)) as [q Q].
   change (3*Z.of_nat P5+9+c5h+target ka 2=mZ h*q) in Q.
   exists (3*q). rewrite (Z.mul_comm 3 q),Z.mul_assoc,<-Q.
   change (uD ucf3A) with 16. change (Z.of_N 40960000) with 40960000. change (Z.of_N 129368) with 129368.
   pose proof (lK_Z ka ltac:(lia)). pose proof scale5. cbn [target]. lia.
Qed.
End Fifth.
End lin3e267_landing.

Module lin3e267_small.
Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e15_cross lin3e39_inst lin3e267_law.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition shortDm ka h i :=
 Z.to_N ((-(4*target ka i+20)) mod 4^Z.of_nat (S (S h))).
Local Opaque PL AP target.
Theorem small_merge ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 let P:=PL ka (S (S i)) in let c:=residue ka h i in
 Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h)))=shortDm ka h i.
Proof.
 intros K J H P c.
 destruct (small_residue ka h i K J H) as [w E]. fold P c in E.
 rewrite (lin3e38_sz.AP_R P (regPL ka _ K)) in E.
 pose proof (pow4_L P) as U.
 destruct (window_multiple ka h i K H) as [q D]. fold P in D. rewrite D in U.
 assert (M:4^Z.of_nat (S (S h))=4*mZ h).
 { unfold mZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
 unfold shortDm. rewrite M.
 replace (12*Z.of_nat P+16+4*c) with
    (-(4*target ka i+20)+(2*q-w)*(4*mZ h)).
 - rewrite Z_mod_plus_full. reflexivity.
 - replace ((2*q-w)*(4*mZ h)) with (8*(q*mZ h)-4*(w*mZ h)) by ring. lia.
Qed.
Theorem small_landing ka h i cl :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 let P:=PL ka (S (S i)) in let c:=residue ka h i in
 WokG (AP P) cl P h c = WokG (target ka i) cl P h 3.
Proof.
 intros K J H P c.
 destruct (small_residue ka h i K J H) as [w E]. fold P c in E.
 assert (R:c mod 4=3) by (unfold c,residue;rewrite mod_mZ_4;exact (cT_mod4 ka K _)).
 unfold WokG. rewrite R. change (3 mod 4) with 3.
 replace (AP P+uD cl-(c-3)) with (target ka i+uD cl-(3-3)+w*mZ h) by lia.
 rewrite Z_mod_plus_full. reflexivity.
Qed.
End lin3e267_small.

Module lin3e269_upper.
Import lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e15_cross lin3e267_law lin3e269_low lin3e269_high lin3e269_suffix.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Theorem upper_word ka i a d X h :
 (3<=ka)%nat -> (3<=i)%nat -> shape a d ->
 Z.of_N X=(a*target ka i+d)%Z -> (h<=ka+2*i+8)%nat ->
 okb (lowW X h)=true /\
 exists s, okGS (lowW X h)=Some (LpN h,s) /\
   4^N.of_nat (S h) <= 3*s + X + 4*N.of_nat h + 4.
Proof.
 intros K I0 W E L.
 assert (C:forall j,(1<=j<=h)%nat -> clearance (Z.of_N X) j).
 { intros j J. rewrite E. exact (all_clear ka i a d j K I0 W ltac:(lia)). }
 destruct (safe_word X h C) as (s & R & H).
 split.
 - apply (okS_okb _ (LpN h) s). rewrite ordinary_tests by apply NF_lowW. exact R.
 - exists s. split;[exact R|].
   unfold strong in H. rewrite lin3r20_jumpc.lowW_length in H.
   pose proof (Tv_lowW X h).
   pose proof (N.mod_le X (4^N.of_nat (S h)) ltac:(apply N.pow_nonzero;lia)).
   lia.
Qed.
End lin3e269_upper.

Module lin3e316_wide.
Import lin3e41_tow lin3e41_fin lin3e38_lvl lin3e9_unit lin3e15_ucls lin3e15_cross lin3e40_lvg lin3e38_sz lin3e38_lvk lin3e40_l3 lin3e40_w3.
Local Open Scope Z_scope.
Definition wide d :=
 RegSz (dP d) /\ dlo d=Z.of_N (RloG (dcl d) (dP d)) /\
 0<=uD (dcl d)<=1000 /\
 WokG (AP (dP d)) (dcl d) (dP d) (dh d) (dc d)=true.
Lemma wide_middle ka a b c : (3<=ka)%nat -> wide (d3K ka a b c).
Proof.
 intro K. split;[exact (regPL ka 2 K)|]. split;[reflexivity|].
 exact (conj uD_cz3 (wokG3_K ka K)).
Qed.
Lemma wide_bounds P :
 RegSz P ->
 4^Z.of_nat P<=AP P /\
 AP P+1000<2*4^Z.of_nat (S P) /\
 4100<=KR P+4-3*AP P.
Proof.
 intro R. pose proof (proj1 R) as H. pose proof (L_A P R).
 pose proof (lin3e38_sz.A_big P R). pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 rewrite (KR_R P R),(AP_R P R),Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem wide_properties d :
 LvD d -> wide d ->
 let P:=dP d in
 dM d<=AP P /\
 LandOb (dcl d) P (dh d) (dc d) (dlo d) (AP P) /\
 (forall r,dlo d<=r<=AP P -> 4100<=KR P+4-3*r).
Proof.
 intros L (R & Low & U & W) P.
 destruct L as (_ & _ & Cl & LO & _ & _ & _ & _ & _ & A & B & _).
 destruct (wide_bounds P R) as (Y & Z0 & F).
 fold P in A,B.
 split;[lia|]. split;[|intros;lia].
 apply LandOb_W;[exact W|exact LO|].
 intros r [H T]. rewrite Low in H. fold P in H. split;[exact H|].
 unfold RloG in H. lia.
Qed.
End lin3e316_wide.

Module lin3w08_pow.
Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Definition fl := (Z*Z)%type.
Definition val (f:fl) : Z := fst f*2^snd f.
Definition okf (f:fl) : Prop := 0<=fst f /\ 0<=snd f.
Definition mulF (f g:fl) : fl := (fst f*fst g,snd f+snd g).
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

Module lin3e722_gap.
Import Individual62 lin3e9_unit lin3e20_zone lin3e27_merge lin3e42_fast lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Lemma paid_band A L p O b c :
 1000000<=A -> 3*L=4*A-1 -> 0<=p -> 12*p+4<=4*A ->
 128*(A*A)<=O<=1024*(A*A) ->
 0<=b -> 4*b<=A -> 0<=c -> 4*c<=A ->
 let g:=(128*A+1)*b+O in
 0<=g /\ A<=g-4+4*c-(24*L-9*p-4)-(8*L-3*p-4)<=2048*(A*A).
Proof.
 intros B E F H L0 J M N C g.
 assert (0<=A*b) by nia. assert (4*(A*b)<=A*A) by nia.
 assert (1000000*A<=A*A) by nia. unfold g. split;lia.
Qed.
Lemma og_digit P : RegA P -> (P mod 4=0)%nat ->
 OGc (S P) (KR P) true mod 4=2.
Proof.
 intros R D. rewrite <-(OGf_eq P R). unfold OGf,PEf.
 apply Nat.mod_divide in D;[|lia]. destruct D as [z ->]. lia.
Qed.
Lemma paid_space P : (128<=P)%nat ->
 2048*(p4 P*p4 P)<=p4 (Pnx P).
Proof.
 intro L. rewrite !p4_eq. change 2048 with (2*4^5).
 rewrite <-Z.mul_assoc, <-!Z.pow_add_r by lia.
 assert (4^(5+(Z.of_nat P+Z.of_nat P)+1)<=4^Z.of_nat (Pnx P)) by
   (apply Z.pow_le_mono_r;unfold Pnx;lia).
 rewrite Z.pow_add_r in H by lia. lia.
Qed.
End lin3e722_gap.

Module lin3w48_pow.
Import lin3e39_inst.
Local Open Scope Z_scope.
Notation fl := lin3w08_pow.fl.
Notation val := lin3w08_pow.val.
Notation okf := lin3w08_pow.okf.
Notation UB := lin3w08_pow.UB.
Notation LB := lin3w08_pow.LB.
Notation mulF := lin3w08_pow.mulF.
Notation ltT := lin3w08_pow.ltT.
Notation geT := lin3w08_pow.geT.
Notation leF := lin3w08_pow.leF.
Notation p2n := lin3w08_pow.p2n.
Notation val_n := lin3w08_pow.val_n.
Notation shift_bounds := lin3w08_pow.shift_bounds.
Notation mulF_val := lin3w08_pow.mulF_val.
Notation pow_xO := lin3w08_pow.pow_xO.
Notation pow_xI := lin3w08_pow.pow_xI.
Notation UB_two := lin3w08_pow.UB_two.
Notation LB_two := lin3w08_pow.LB_two.
Notation lt_two := lin3w08_pow.lt_two.
Notation ge_two := lin3w08_pow.ge_two.
Notation le_bounds := lin3w08_pow.le_bounds.
Notation lamT_low := lin3w08_pow.lamT_low.
Section Width.
Variable W : Z.
Definition cutW (c:Z) : Z := Z.max 0 (Z.log2 c+1-W).
Definition upW (f:fl) : fl := let s:=cutW (fst f) in if s =? 0 then f else (Z.shiftr (fst f) s+1,snd f+s).
Definition dnW (f:fl) : fl := let s:=cutW (fst f) in if s =? 0 then f else (Z.shiftr (fst f) s,snd f+s).
Definition mulUW (f g:fl) : fl := upW (mulF f g).
Definition mulDW (f g:fl) : fl := dnW (mulF f g).
Fixpoint powUW (f:fl) (p:positive) : fl :=
 match p with xH => f | xO q => let h:=powUW f q in mulUW h h | xI q => let h:=powUW f q in mulUW f (mulUW h h) end.
Fixpoint powDW (f:fl) (p:positive) : fl :=
 match p with xH => f | xO q => let h:=powDW f q in mulDW h h | xI q => let h:=powDW f q in mulDW f (mulDW h h) end.
Lemma cutW_n c : 0<=cutW c. Proof. unfold cutW. lia. Qed.
Lemma upW_ok x f : UB x f -> UB x (upW f).
Proof.
 intros ((C & A) & H). unfold upW. destruct (Z.eqb_spec (cutW (fst f)) 0) as [E|E];[repeat split;assumption|].
 pose proof (cutW_n (fst f)) as S. destruct (shift_bounds (fst f) (cutW (fst f)) C S) as (B1 & _ & B3).
 cbv zeta. split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd].
 rewrite (Z.add_comm (snd f)),Z.pow_add_r,Z.mul_assoc by assumption.
 apply (Z.le_trans _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact B3].
Qed.
Lemma dnW_ok x f : LB x f -> LB x (dnW f).
Proof.
 intros ((C & A) & H). unfold dnW. destruct (Z.eqb_spec (cutW (fst f)) 0) as [E|E];[repeat split;assumption|].
 pose proof (cutW_n (fst f)) as S. destruct (shift_bounds (fst f) (cutW (fst f)) C S) as (B1 & B2 & _).
 cbv zeta. split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd].
 rewrite (Z.add_comm (snd f)),Z.pow_add_r,Z.mul_assoc by assumption.
 refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact B2].
Qed.
Lemma mulUW_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulUW f g).
Proof.
 intros X Y (F & A) (G & B). apply upW_ok. destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;assumption.
Qed.
Lemma mulDW_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulDW f g).
Proof.
 intros (F & A) (G & B). apply dnW_ok. destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;[apply val_n;exact F|exact A|apply val_n;exact G|exact B].
Qed.
Theorem powUW_ok x f p : 0<=x -> UB x f -> UB (x^Zpos p) (powUW f p).
Proof.
 intros X H. induction p as [q IH|q IH|].
 - rewrite pow_xI. cbn [powUW]. cbv zeta. assert (N:0<=x^Zpos q) by (apply Z.pow_nonneg;exact X).
   apply mulUW_ok;[exact X|apply Z.mul_nonneg_nonneg;exact N|exact H|apply mulUW_ok;assumption].
 - rewrite pow_xO. cbn [powUW]. cbv zeta. assert (N:0<=x^Zpos q) by (apply Z.pow_nonneg;exact X).
   apply mulUW_ok;assumption.
 - rewrite Z.pow_1_r. exact H.
Qed.
Theorem powDW_ok x f p : LB x f -> LB (x^Zpos p) (powDW f p).
Proof.
 intro H. induction p as [q IH|q IH|].
 - rewrite pow_xI. cbn [powDW]. cbv zeta. apply mulDW_ok;[exact H|apply mulDW_ok;exact IH].
 - rewrite pow_xO. cbn [powDW]. cbv zeta. apply mulDW_ok;exact IH.
 - rewrite Z.pow_1_r. exact H.
Qed.
End Width.
Definition baseW : Z := 1024.
Definition expW (p:positive) : Z := Zpos (Pos.size p)+128.
Definition upN (f:fl) : fl := upW baseW f.
Definition dnN (f:fl) : fl := dnW baseW f.
Definition mulU (f g:fl) : fl := mulUW baseW f g.
Definition mulD (f g:fl) : fl := mulDW baseW f g.
Definition powU (f:fl) (p:positive) : fl := let w:=expW p in powUW w (upW w f) p.
Definition powD (f:fl) (p:positive) : fl := let w:=expW p in powDW w (dnW w f) p.
Lemma upN_ok x f : UB x f -> UB x (upN f). Proof. apply upW_ok. Qed.
Lemma dnN_ok x f : LB x f -> LB x (dnN f). Proof. apply dnW_ok. Qed.
Lemma mulU_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulU f g). Proof. apply mulUW_ok. Qed.
Lemma mulD_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulD f g). Proof. apply mulDW_ok. Qed.
Theorem powU_ok x f p : 0<=x -> UB x f -> UB (x^Zpos p) (powU f p).
Proof. intros X H. unfold powU. cbv zeta. apply powUW_ok;[exact X|apply upW_ok;exact H]. Qed.
Theorem powD_ok x f p : LB x f -> LB (x^Zpos p) (powD f p).
Proof. intro H. unfold powD. cbv zeta. apply powDW_ok. apply dnW_ok. exact H. Qed.
Lemma UB_const c : 0<=c -> UB c (upN (c,0)).
Proof. intro C. apply upN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Lemma LB_const c : 0<=c -> LB c (dnN (c,0)).
Proof. intro C. apply dnN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Theorem pow_lt l lf p t X : 0<=l -> 0<=t -> UB l lf -> ltT (mulU (powU lf p) (upN (t,0))) X=true -> l^Zpos p*t<2^X.
Proof.
 intros L T U H. refine (lt_two _ _ _ _ H).
 apply mulU_ok;[apply Z.pow_nonneg;exact L|exact T|apply powU_ok;assumption|apply UB_const;exact T].
Qed.
Theorem pow_ge l lf p t X : 0<=t -> LB l lf -> geT (mulD (powD lf p) (dnN (t,0))) X=true -> 2^X<=l^Zpos p*t.
Proof.
 intros T U H. refine (ge_two _ _ _ _ H). apply mulD_ok;[apply powD_ok;exact U|apply LB_const;exact T].
Qed.
End lin3w48_pow.
