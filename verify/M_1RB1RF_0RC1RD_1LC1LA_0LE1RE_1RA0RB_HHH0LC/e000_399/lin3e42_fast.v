From L3 Require lin3d25_window lin3m2_ahalf lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr lin3e17_law lin3e38_k2 lin3e39_sz lin3e39_inst.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e38_sz lin3e38_lvl.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
