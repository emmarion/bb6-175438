From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e17_law lin3e20_zone lin3e27_merge lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e39_sz lin3e102_model.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition SzOK (n : nat) : Prop := RegSz n /\ ChSz n /\ RegSz (Pnx n).
Theorem szPL ka i : (3 <= ka)%nat -> SzOK (PL ka i).
Proof. intro Hk. split; [exact (regPL ka i Hk)|]. split; [exact (chPL ka i Hk)|exact (regPL ka (S i) Hk)]. Qed.
Lemma mL_L n : mL (Z.of_nat n) = Z.of_N (LpN n).
Proof.
  unfold mL. pose proof (pow4_L n) as E. rewrite Nat2Z.inj_succ in E. unfold Z.succ in E. rewrite E.
  replace (3 * Z.of_N (LpN n) + 1 - 1) with (Z.of_N (LpN n) * 3) by ring. apply Z.div_mul. lia.
Qed.
Section Cst.
Variable n : nat.
Hypothesis HS : SzOK n.
Let HR : RegSz n. Proof. exact (proj1 HS). Qed.
Let HC : ChSz n. Proof. exact (proj1 (proj2 HS)). Qed.
Let HR2 : RegSz (Pnx n). Proof. exact (proj2 (proj2 HS)). Qed.
Let Hn : (976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Local Notation p := (Z.of_nat n).
Theorem mK_R : mK p = KR n.
Proof. unfold mK. rewrite mL_L, (KR_R n HR). reflexivity. Qed.
Theorem mCw_R : mCw p = Cw (S n) true.
Proof. unfold mCw. rewrite mL_L, (Cw_R n HR). reflexivity. Qed.
Theorem mcK_R : mcK p = cK n.
Proof.
  unfold mcK. pose proof (cK_closed n) as E. rewrite Nat2Z.inj_succ in E. unfold Z.succ in E. rewrite <- E.
  rewrite Z.mul_comm. apply Z.div_mul. lia.
Qed.
Theorem mPE_R : mPE p = PEc (S n) (KR n) true.
Proof.
  unfold mPE, PEc. rewrite mK_R, mCw_R, mcK_R. replace (S n - 1)%nat with n by lia.
  replace (Z.of_nat (2 * S n - 3)) with (2 * p - 1) by lia. replace (Z.of_nat (2 * S n + 2)) with (2 * p + 4) by lia.
  cbn [hdd]. change (Z.of_nat 0 + 1) with 1. rewrite Z.mul_1_r. reflexivity.
Qed.
Theorem mpsiE0_R : mpsiE0 p = psi (FE (2 * S n + 2) tE) 0.
Proof. unfold mpsiE0. rewrite (psiE0_R n HR HC). reflexivity. Qed.
End Cst.
