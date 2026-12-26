From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e12_unit2 lin3e12_inv2 lin3e17_law lin3e17_bval lin3e27_merge lin3e28_merge lin3e35_kap lin3e35_hcr lin3e37_winc lin3e34_tr lin3e38_sz.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma p4_lin n : (5 <= n)%nat -> 100 * Z.of_nat n <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [lia|]. intro H. destruct (Nat.eq_dec n 4) as [->|Hne]; [vm_compute; discriminate|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. specialize (IH ltac:(lia)). lia.
Qed.
Section RegOG.
Variable n : nat.
Hypothesis HR : RegSz n.
Let Hn : (976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Theorem OG_R : 4096 * (4 ^ Z.of_nat n * 4 ^ Z.of_nat n) - 5000 * 4 ^ Z.of_nat n <= 15 * OGc (S n) (KR n) true.
Proof.
  unfold OGc, CB. rewrite (Cw_R n HR). unfold offR. cbn [isOdd levF regN hdd N.eqb].
  replace (S n - 1)%nat with n by lia. rewrite (KR_R n HR).
  pose proof (cK_closed n) as EC. pose proof (qK_closed n) as EQk. pose proof (pow4_L n) as EQ.
  pose proof (LpN_lin n) as Hl.
  assert (E2 : 4 * 4 ^ Z.of_nat (2 * S n - 3) = 4 ^ Z.of_nat n * 4 ^ Z.of_nat n).
  { rewrite <- Z.pow_add_r by lia. replace (4 * 4 ^ Z.of_nat (2 * S n - 3)) with (4 ^ 1 * 4 ^ Z.of_nat (2 * S n - 3)) by lia.
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (E16 : 16 ^ Z.of_nat (S n) = 16 * (4 ^ Z.of_nat n * 4 ^ Z.of_nat n)).
  { change 16 with (4 * 4) at 1. rewrite Z.pow_mul_l. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia. ring. }
  rewrite E16 in EC. rewrite LpN_S.
  rewrite !Nat2Z.inj_succ in *. rewrite !Z.pow_succ_r in * by lia.
  change (Z.of_nat 0) with 0.
  pose proof (A_big n HR) as HA.
  replace (Z.of_N (4 * LpN n + 1 + 1)) with (4 * Z.of_N (LpN n) + 2) by lia.
  assert (HPL : 4 * Z.of_nat n + 1 <= Z.of_N (LpN n)) by lia.
  revert EC EQk EQ E2 HA HPL. generalize (4 ^ Z.of_nat (2 * S n - 3)), (lin3e17_law.cK n), (Z.of_N (lin3e17_law.qK n)), (4 ^ Z.of_nat n), (Z.of_N (LpN n)).
  intros A3 c qk A L EC EQk EQ E2 HA HPL.
  assert (HL : 3 * L = 4 * A - 1) by lia.
  assert (HT : 3 * ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16)))
               = (32 * A + 1) * (48 * A - 12 - 36 * Z.of_nat n - 60)) by (replace (48 * A - 12) with (36 * L) by lia; ring).
  assert (HX : 3 * ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16))) <= 1536 * (A * A) + 48 * A).
  { rewrite HT. replace (1536 * (A * A) + 48 * A) with ((32 * A + 1) * (48 * A)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (HAA : 1000000 * A <= A * A) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_opp_l. clear HT.
  revert EC E2 HX HAA. generalize ((32 * A + 1) * (24 * L - 9 * Z.of_nat n - 4 + (-12 * L - 3 * Z.of_nat n - 16))), (A * A).
  intros X AA EC E2 HX HAA. lia.
Qed.
Theorem LvK_R h c lam kap ent k0 : 2 <= lam -> Wok2 n h c = true ->
  mwin ent n k0 h (Z.to_N ((12 * Z.of_nat n + 16 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true ->
  LvK n h c lam kap (Z.of_N (RloN2 n)) ((4 ^ Z.of_nat n - (12 * Z.of_nat n + 16)) / 4) ent k0 (12 * Z.of_nat n + 16).
Proof.
  intros Hlam HW Hwin.
  pose proof (A_big n HR) as HA. pose proof (L_A n HR) as EL. pose proof (p4_lin n ltac:(clear - Hn; lia)) as HnA.
  pose proof (KR_R n HR) as EK. pose proof (UK_R n HR) as EU. pose proof (AP_R n HR) as EAP. pose proof OG_R as HOG.
  set (A := 4 ^ Z.of_nat n) in *. set (D := 12 * Z.of_nat n + 16) in *.
  set (M := (A - D) / 4).
  assert (HM1 : 4 * M <= A - D) by (unfold M; apply Z.mul_div_le; lia).
  assert (HM0 : 0 <= M) by (unfold M; apply Z.div_pos; unfold D; lia).
  assert (ES : 4 ^ Z.of_nat (S n) = 4 * A) by (unfold A; rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  unfold LvK. fold A. fold D.
  split; [clear - Hn; lia|]. split; [exact Hlam|]. split; [exact HW|]. split; [clear; lia|].
  split.
  { intros r [Hr1 Hr2]. unfold RangeZ2. rewrite EAP, ES. unfold RloN2 in *. unfold D in *. lia. }
  split.
  { intros r [Hr1 Hr2]. rewrite EK. unfold D in *. lia. }
  split.
  { unfold D. symmetry. exact (D0_R n HR). }
  split; [exact Hwin|]. split.
  { unfold D, A. exact (hhbc_R n HR). }
  split; [unfold D; lia|]. split; [lia|]. split.
  { assert (HAA : 1000000 * A <= A * A) by (apply Z.mul_le_mono_nonneg_r; lia).
    revert HOG HAA. generalize (OGc (S n) (KR n) true), (A * A). intros OG AA HOG HAA. rewrite EK, EU. unfold D in *. lia. }
  split; [rewrite EK, EU; unfold D in *; lia|]. split; [rewrite EU; unfold D in *; lia|].
  rewrite lin3e0_fastphi.LpF_eq. unfold D in *. lia.
Qed.
End RegOG.
