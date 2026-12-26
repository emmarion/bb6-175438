From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e20_zone lin3e35_kap lin3e35_cst lin3e38_sz.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint PL (ka i : nat) : nat := match i with O => PK ka | S i' => Pnx (PL ka i') end.
Fixpoint Lm (i : nat) : N := match i with O => 0 | S i' => 4 * Lm i' + 1 end.
Lemma Lm_S i : Lm (S i) = LpN i.
Proof. induction i as [|i IH]; [reflexivity|]. change (Lm (S (S i))) with (4 * Lm (S i) + 1). rewrite IH, LpN_S. reflexivity. Qed.
Lemma LpN_add k i : LpN (k + i) = (3 * Lm i + 1) * LpN k + Lm i.
Proof.
  induction i as [|i IH]; [replace (k + 0)%nat with k by lia; cbn [Lm]; lia|].
  replace (k + S i)%nat with (S (k + i)) by lia. rewrite LpN_S, IH. cbn [Lm]. lia.
Qed.
Lemma Lm_ge i : N.of_nat i <= Lm i.
Proof. induction i as [|i IH]; [cbn; lia|]. cbn [Lm]. lia. Qed.
Lemma Lm_ge5 t : (2 <= t)%nat -> 5 <= Lm t.
Proof. intro H. destruct t as [|[|t]]; try lia. cbn [Lm]. lia. Qed.
Lemma PL_fam ka i : (1 <= ka)%nat -> N.of_nat (PL ka i) + 8 * Lm i = 46 * LpN (ka - 1 + i) + 10.
Proof.
  intro Hk. induction i as [|i IH].
  - replace (ka - 1 + 0)%nat with (ka - 1)%nat by lia. cbn [PL Lm]. unfold PK, P0K, lK. lia.
  - replace (ka - 1 + S i)%nat with (S (ka - 1 + i)) by lia. rewrite LpN_S. cbn [PL Lm]. unfold Pnx. lia.
Qed.
Lemma tailm1 i : (1 <= i)%nat -> cellsW (blkN i (N.of_nat i - 1)) = N.of_nat i + 1.
Proof.
  induction i as [|i IH]; [lia|]. intros _. destruct i as [|i]; [reflexivity|].
  pose proof (LpN_lin (S i)) as Hl. rewrite blkN_D by lia. cbn [cellsW ccl].
  replace (N.of_nat (S (S i)) - 1 - 1) with (N.of_nat (S i) - 1) by lia. rewrite IH by lia. lia.
Qed.
Lemma tailG0 i c : (1 <= i)%nat -> 1 <= c -> c <= 3 ->
  cellsW (blkN (S i) (N.of_nat (S i) + 8 * LpN (i - 1) + 5 - c)) = N.of_nat (S i) + c - 1.
Proof.
  intros Hi Hc1 Hc3. pose proof (LpN_lin (i - 1)) as Hl.
  assert (EL : LpN i = 4 * LpN (i - 1) + 1) by (replace i with (S (i - 1)) at 1 by lia; apply LpN_S).
  rewrite blkN_B by lia. cbn [cellsW ccl].
  replace (N.of_nat (S i) + 8 * LpN (i - 1) + 5 - c - 2 * LpN i - 2) with (N.of_nat i + 2 - c) by lia.
  assert (Hc : c = 1 \/ c = 2 \/ c = 3) by lia. destruct Hc as [->|[->| ->]].
  - replace (N.of_nat i + 2 - 1) with (N.of_nat i + 1) by lia. rewrite tail1 by lia. lia.
  - replace (N.of_nat i + 2 - 2) with (N.of_nat i + 0) by lia. rewrite tail0. lia.
  - replace (N.of_nat i + 2 - 3) with (N.of_nat i - 1) by lia. rewrite tailm1 by lia. lia.
Qed.
Lemma tailG i c : (1 <= i)%nat -> 1 <= c -> c <= 3 -> forall m, (S i <= m)%nat ->
  cellsW (blkN m (N.of_nat m + 8 * LpN (i - 1) + 5 - c)) = N.of_nat m + c - 1.
Proof.
  intros Hi Hc1 Hc3. induction m as [|m IH]; [lia|]. intro Hm.
  destruct (Nat.eq_dec m i) as [->|Hne]; [exact (tailG0 i c Hi Hc1 Hc3)|].
  assert (Hmi : (S i <= m)%nat) by lia.
  assert (HL : N.of_nat m + (8 * LpN (i - 1) + 5 - c) + 1 <= LpN m).
  { replace m with ((i - 1) + (m - (i - 1)))%nat at 2 by lia. rewrite LpN_add.
    pose proof (Lm_ge (m - (i - 1))) as Hg. pose proof (LpN_lin (i - 1)) as Hl.
    assert (H5 : 5 <= Lm (m - (i - 1))) by (apply Lm_ge5; lia).
    assert (HX : 5 * LpN (i - 1) <= Lm (m - (i - 1)) * LpN (i - 1)) by (apply N.mul_le_mono_r; exact H5).
    replace ((3 * Lm (m - (i - 1)) + 1) * LpN (i - 1)) with (3 * (Lm (m - (i - 1)) * LpN (i - 1)) + LpN (i - 1)) by lia.
    revert HX Hg H5. generalize (Lm (m - (i - 1)) * LpN (i - 1)), (Lm (m - (i - 1))). intros X Y HX Hg H5. lia. }
  replace (N.of_nat (S m) + 8 * LpN (i - 1) + 5 - c) with (N.of_nat (S m) + (8 * LpN (i - 1) + 5 - c)) by lia.
  rewrite tail_step by exact HL.
  replace (N.of_nat m + (8 * LpN (i - 1) + 5 - c)) with (N.of_nat m + 8 * LpN (i - 1) + 5 - c) by lia.
  rewrite (IH Hmi). lia.
Qed.
Lemma kapP_famG k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> N.of_nat k + j + 1 <= LpN k -> N.of_nat n + c + j = 46 * LpN k + 15 ->
  kapG c n = N.of_nat n - N.of_nat k + cellsW (blkN k (N.of_nat k + j)).
Proof.
  intros Hk Hc1 Hc3 Hj E. pose proof (LpN_lin k) as Hl.
  replace n with ((n - (k + 3)) + S (S (S k)))%nat by lia.
  rewrite kapG_split by (try rewrite !LpN_S; lia).
  rewrite (blkN_C (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_D (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_B k) by (rewrite !LpN_S; lia).
  cbn [cellsW ccl]. rewrite !LpN_S.
  replace (64 * LpN k + 21) with (4 * (4 * (4 * LpN k + 1) + 1) + 1) by lia.
  match goal with |- context [blkN k ?r] => replace r with (N.of_nat k + j) by lia end.
  lia.
Qed.
Theorem regPL ka i : (3 <= ka)%nat -> RegSz (PL ka i).
Proof.
  intro Hk. destruct i as [|i]; [exact (regP ka Hk)|].
  pose proof (PL_fam ka (S i) ltac:(lia)) as E. rewrite Lm_S in E.
  set (K := (ka - 1 + S i)%nat) in *. set (n := PL ka (S i)) in *.
  pose proof (LpN_add (ka - 1) (S i)) as EK. fold K in EK. rewrite Lm_S in EK.
  pose proof (LpN_lin (ka - 1)) as Hl. pose proof (LpN_ge21 (ka - 1) ltac:(lia)) as H21.
  pose proof (Lm_ge (S i)) as Hg. rewrite Lm_S in Hg.
  assert (HX : 21 * LpN i <= LpN i * LpN (ka - 1)) by (rewrite (N.mul_comm (LpN i)); apply N.mul_le_mono_r; exact H21).
  replace ((3 * LpN i + 1) * LpN (ka - 1)) with (3 * (LpN i * LpN (ka - 1)) + LpN (ka - 1)) in EK by lia.
  assert (HKi : (S (S i) <= K)%nat) by (unfold K; lia).
  assert (HK2 : (2 <= K)%nat) by lia.
  assert (Hi1 : (1 <= S i)%nat) by lia.
  pose proof (tailG (S i) 3 Hi1 ltac:(lia) ltac:(lia) K HKi) as T3.
  pose proof (tailG (S i) 2 Hi1 ltac:(lia) ltac:(lia) K HKi) as T2.
  pose proof (tailG (S i) 1 Hi1 ltac:(lia) ltac:(lia) K HKi) as T1.
  replace (S i - 1)%nat with i in T3, T2, T1 by lia.
  revert EK HX. generalize (LpN i * LpN (ka - 1)). intros X EK HX.
  split; [lia|]. split; [|split; [|split]].
  - rewrite (kapP_famG K 3 n (8 * LpN i + 5 - 3)) by lia.
    replace (N.of_nat K + (8 * LpN i + 5 - 3)) with (N.of_nat K + 8 * LpN i + 5 - 3) by lia. rewrite T3. lia.
  - rewrite (kapP_famG K 2 n (8 * LpN i + 5 - 2)) by lia.
    replace (N.of_nat K + (8 * LpN i + 5 - 2)) with (N.of_nat K + 8 * LpN i + 5 - 2) by lia. rewrite T2. lia.
  - rewrite (kapP_famG K 1 n (8 * LpN i + 5 - 1)) by lia.
    replace (N.of_nat K + (8 * LpN i + 5 - 1)) with (N.of_nat K + 8 * LpN i + 5 - 1) by lia. rewrite T1. lia.
  - rewrite (kapP_famG K 1 (S n) (8 * LpN i + 5 - 2)) by lia.
    replace (N.of_nat K + (8 * LpN i + 5 - 2)) with (N.of_nat K + 8 * LpN i + 5 - 2) by lia. rewrite T2. lia.
Qed.
