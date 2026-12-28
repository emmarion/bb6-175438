(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb e12_to_e12_place e15_to_e17_bval e27_to_e38_up e35_to_e702_origin
 e37_to_e127_toti e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e102_model.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e38_lvl.
Import lin3b1_jump lin3s7_blk lin3e20_zone lin3e35_kap lin3e35_cst lin3e38_sz.
Local Open Scope N_scope.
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
  intros Hk Hc1 Hc3 Hj E.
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
End lin3e38_lvl.

Module lin3e39_sz.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e9_inst lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law
 lin3e30_gen lin3e30_e2c lin3e35_kap lin3e35_cst lin3e35_hcr lin3e36_deb lin3e38_sz lin3e38_lvl lin3e38_k2.
Local Open Scope N_scope.
Lemma tailE0 i t : (1 <= i)%nat -> 4 <= t -> t <= 6 ->
  cellsW (blkN (S (S i)) (N.of_nat (S (S i)) + 16 * LpN (i - 1) + t)) = N.of_nat (S (S i)) + 4 - t.
Proof.
  intros Hi Ht4 Ht6. pose proof (LpN_lin (i - 1)) as Hl.
  assert (EL : LpN i = 4 * LpN (i - 1) + 1) by (replace i with (S (i - 1)) at 1 by lia; apply LpN_S).
  rewrite blkN_C by (rewrite LpN_S, EL; lia). cbn [cellsW ccl]. rewrite LpN_S, EL.
  assert (Hc : t = 4 \/ t = 5 \/ t = 6) by lia. destruct Hc as [->|[->| ->]].
  - replace (N.of_nat (S (S i)) + 16 * LpN (i - 1) + 4 - (4 * (4 * LpN (i - 1) + 1) + 1) - 1) with (N.of_nat (S i) - 1) by lia.
    rewrite tailm1 by lia. lia.
  - replace (N.of_nat (S (S i)) + 16 * LpN (i - 1) + 5 - (4 * (4 * LpN (i - 1) + 1) + 1) - 1) with (N.of_nat (S i) + 0) by lia.
    rewrite tail0. lia.
  - replace (N.of_nat (S (S i)) + 16 * LpN (i - 1) + 6 - (4 * (4 * LpN (i - 1) + 1) + 1) - 1) with (N.of_nat (S i) + 1) by lia.
    rewrite tail1 by lia. lia.
Qed.
Lemma Lm_ge21 t : (3 <= t)%nat -> 21 <= Lm t.
Proof. intro H. destruct t as [|[|[|t]]]; try lia. cbn [Lm]. lia. Qed.
Lemma tailE_room i m : (1 <= i)%nat -> (S (S i) <= m)%nat -> N.of_nat m + (16 * LpN (i - 1) + 6) + 1 <= LpN m.
Proof.
  intros Hi Hm. replace m with ((i - 1) + (m - (i - 1)))%nat at 2 by lia. rewrite LpN_add.
  pose proof (Lm_ge (m - (i - 1))) as Hg. pose proof (LpN_lin (i - 1)) as Hl.
  assert (H21 : 21 <= Lm (m - (i - 1))) by (apply Lm_ge21; lia).
  assert (HX : 21 * LpN (i - 1) <= Lm (m - (i - 1)) * LpN (i - 1)) by (apply N.mul_le_mono_r; exact H21).
  replace ((3 * Lm (m - (i - 1)) + 1) * LpN (i - 1)) with (3 * (Lm (m - (i - 1)) * LpN (i - 1)) + LpN (i - 1)) by lia.
  revert HX Hg H21. generalize (Lm (m - (i - 1)) * LpN (i - 1)), (Lm (m - (i - 1))). intros X Y HX Hg H21. lia.
Qed.
Lemma tailE i t : (1 <= i)%nat -> 4 <= t -> t <= 6 -> forall m, (S (S i) <= m)%nat ->
  cellsW (blkN m (N.of_nat m + 16 * LpN (i - 1) + t)) = N.of_nat m + 4 - t.
Proof.
  intros Hi Ht4 Ht6. induction m as [|m IH]; [lia|]. intro Hm.
  destruct (Nat.eq_dec m (S i)) as [->|Hne]; [exact (tailE0 i t Hi Ht4 Ht6)|].
  assert (Hmi : (S (S i) <= m)%nat) by lia. pose proof (tailE_room i m Hi Hmi) as HL.
  replace (N.of_nat (S m) + 16 * LpN (i - 1) + t) with (N.of_nat (S m) + (16 * LpN (i - 1) + t)) by lia.
  rewrite tail_step by lia.
  replace (N.of_nat m + (16 * LpN (i - 1) + t)) with (N.of_nat m + 16 * LpN (i - 1) + t) by lia.
  rewrite (IH Hmi). lia.
Qed.
Lemma nb_tailE i : (1 <= i)%nat -> forall m, (S (S i) <= m)%nat -> nb (blkN m (N.of_nat m + 16 * LpN (i - 1) + 5)).
Proof.
  intros Hi. induction m as [|m IH]; [lia|]. intro Hm. pose proof (LpN_lin (i - 1)) as Hl.
  destruct (Nat.eq_dec m (S i)) as [->|Hne].
  - assert (EL : LpN i = 4 * LpN (i - 1) + 1) by (replace i with (S (i - 1)) at 1 by lia; apply LpN_S).
    rewrite blkN_C by (rewrite LpN_S, EL; lia). apply nb_cons; [discriminate|]. rewrite LpN_S, EL.
    replace (N.of_nat (S (S i)) + 16 * LpN (i - 1) + 5 - (4 * (4 * LpN (i - 1) + 1) + 1) - 1) with (N.of_nat (S i) + 0) by lia.
    apply nb_tail; lia.
  - assert (Hmi : (S (S i) <= m)%nat) by lia. pose proof (tailE_room i m Hi Hmi) as HL.
    rewrite blkN_D by lia. apply nb_cons; [discriminate|].
    replace (N.of_nat (S m) + 16 * LpN (i - 1) + 5 - 1) with (N.of_nat m + 16 * LpN (i - 1) + 5) by lia. exact (IH Hmi).
Qed.
Lemma kapE_famG k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> N.of_nat (S k) + j + 1 <= LpN (S k) -> N.of_nat n + c + j = 92 * LpN k + 30 ->
  kapG c n = N.of_nat n - N.of_nat k + cellsW (blkN (S k) (N.of_nat (S k) + j)).
Proof.
  intros Hk Hc1 Hc3 Hj E. rewrite LpN_S in Hj.
  replace n with ((n - (k + 4)) + S (S (S (S k))))%nat by lia.
  rewrite kapG_split by (try rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S (S k)))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_C (S k)) by (rewrite !LpN_S; lia).
  cbn [cellsW ccl]. rewrite !LpN_S.
  match goal with |- context [blkN (S k) ?r] => replace r with (N.of_nat (S k) + j) by lia end.
  lia.
Qed.
Lemma nbE_famG k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> N.of_nat (S k) + j + 1 <= LpN (S k) -> N.of_nat n + c + j = 92 * LpN k + 30 ->
  nb (blkN (S k) (N.of_nat (S k) + j)) -> nb (blkN n (LpN n - c)).
Proof.
  intros Hk Hc1 Hc3 Hj E Hnb. rewrite LpN_S in Hj.
  replace n with ((n - (k + 4)) + S (S (S (S k))))%nat by lia.
  rewrite blk_tops by (try rewrite !LpN_S; lia). apply nb_repA.
  rewrite (blkN_B (S (S (S k)))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_C (S k)) by (rewrite !LpN_S; lia).
  do 3 (apply nb_cons; [discriminate|]). rewrite !LpN_S.
  match goal with |- context [blkN (S k) ?r] => replace r with (N.of_nat (S k) + j) by lia end.
  exact Hnb.
Qed.
Definition ChSz (n : nat) : Prop :=
  kapG 3 (2 * n + 3) = N.of_nat (2 * n + 3) + 1 /\ kapG 1 (2 * n + 3) = N.of_nat (2 * n + 3) - 1 /\
  kapG 1 (2 * n + 4) = N.of_nat (2 * n + 4) /\ nb (blkN (2 * n + 3) (LpN (2 * n + 3) - 2)).
Theorem chP ka : (3 <= ka)%nat -> ChSz (PK ka).
Proof.
  intro Hk. split; [exact (kap3_PE1K ka Hk)|]. split; [|split].
  - pose proof (kap1_PE1K ka Hk) as E. replace (2 * S (PK ka) + 1)%nat with (2 * PK ka + 3)%nat in E by lia. exact E.
  - pose proof (kap1_PEK ka Hk) as E. replace (2 * S (PK ka) + 2)%nat with (2 * PK ka + 4)%nat in E by lia. exact E.
  - apply (nbE_fam (ka - 1) 2 (2 * PK ka + 3) 5); unfold PK, P0K, lK; lia.
Qed.
Theorem chPL ka i : (3 <= ka)%nat -> ChSz (PL ka i).
Proof.
  intro Hk. destruct i as [|i]; [exact (chP ka Hk)|].
  pose proof (PL_fam ka (S i) ltac:(lia)) as E. rewrite Lm_S in E.
  set (K := (ka - 1 + S i)%nat) in *. set (n := PL ka (S i)) in *.
  assert (Hi1 : (1 <= S i)%nat) by lia.
  assert (HKi : (S (S (S i)) <= S K)%nat) by (unfold K; lia).
  pose proof (tailE_room (S i) (S K) Hi1 HKi) as HR. replace (S i - 1)%nat with i in HR by lia.
  pose proof (tailE (S i) 4 Hi1 ltac:(lia) ltac:(lia) (S K) HKi) as T4.
  pose proof (tailE (S i) 5 Hi1 ltac:(lia) ltac:(lia) (S K) HKi) as T5.
  pose proof (tailE (S i) 6 Hi1 ltac:(lia) ltac:(lia) (S K) HKi) as T6.
  pose proof (nb_tailE (S i) Hi1 (S K) HKi) as TN.
  replace (S i - 1)%nat with i in T4, T5, T6, TN by lia.
  assert (HLK : 16 * LpN i + 5 <= LpN K).
  { unfold K. replace (ka - 1 + S i)%nat with (i + ka)%nat by lia. rewrite LpN_add. pose proof (Lm_ge21 ka Hk) as H21.
    assert (HX : 21 * LpN i <= Lm ka * LpN i) by (apply N.mul_le_mono_r; exact H21).
    replace ((3 * Lm ka + 1) * LpN i) with (3 * (Lm ka * LpN i) + LpN i) by lia. revert HX. generalize (Lm ka * LpN i). intros; lia. }
  pose proof (LpN_lin K) as HlK. clearbody K n.
  split; [|split; [|split]].
  - rewrite (kapE_famG K 3 (2 * n + 3) (16 * LpN i + 4)) by lia.
    replace (N.of_nat (S K) + (16 * LpN i + 4)) with (N.of_nat (S K) + 16 * LpN i + 4) by lia. rewrite T4. lia.
  - rewrite (kapE_famG K 1 (2 * n + 3) (16 * LpN i + 6)) by lia.
    replace (N.of_nat (S K) + (16 * LpN i + 6)) with (N.of_nat (S K) + 16 * LpN i + 6) by lia. rewrite T6. lia.
  - rewrite (kapE_famG K 1 (2 * n + 4) (16 * LpN i + 5)) by lia.
    replace (N.of_nat (S K) + (16 * LpN i + 5)) with (N.of_nat (S K) + 16 * LpN i + 5) by lia. rewrite T5. lia.
  - apply (nbE_famG K 2 (2 * n + 3) (16 * LpN i + 5)); try lia.
    replace (N.of_nat (S K) + (16 * LpN i + 5)) with (N.of_nat (S K) + 16 * LpN i + 5) by lia. exact TN.
Qed.
Local Open Scope Z_scope.
Definition CONL (n : nat) : Z :=
  CONa (KR n) (lin3d25_window.UoN n + lin3s6_kd.KdC n) (OGc (S n) (KR n) true) (PEc (S n) (KR n) true)
       (psi (FE (2 * S n + 2) tE) 0) (Z.of_nat (lin3m2_ahalf.cOv (2 * S n + 2))) (Z.of_nat (2 * n + 3))
       (psi (FO (2 * (2 * n + 3) + 3) tE) 0)
       (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * n + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * n + 3) + 3)))
       (Z.of_nat (debc (2 * n + 3)) + U16' n) (Z.of_N (LpN (2 * n + 4))).
Lemma FF_LfG n : lin3e16_child.FF (2 * n + 3) = 3 * Z.of_N (LpN (2 * n + 4)) + 1.
Proof. unfold lin3e16_child.FF. rewrite <- pow4_L. f_equal. lia. Qed.
Section Ch.
Variable n : nat.
Hypothesis HR : RegSz n.
Hypothesis HC : ChSz n.
Hypothesis HR2 : RegSz (Pnx n).
Let Hn : (976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Theorem U16c_R : U16' n = 8 * Z.of_N (LpN (2 * n + 3)) - 6 * Z.of_nat n - 8.
Proof. rewrite U16'_fast, <- U16_fast, (U16_gen (2 * n + 3) ltac:(lia)). rewrite (proj1 HC). lia. Qed.
Theorem debc_R : debc (2 * n + 3) = 4%nat.
Proof. apply debc_blkN; [lia|]. exact (proj2 (proj2 (proj2 HC))). Qed.
Theorem ccU_R : Z.of_nat (debc (2 * n + 3)) + U16' n = 8 * Z.of_N (LpN (2 * n + 3)) - 6 * Z.of_nat n - 4.
Proof. rewrite U16c_R, debc_R. lia. Qed.
Theorem psiO0_R : psi (FO (2 * (2 * n + 3) + 3) tE) 0 = - (28 * Z.of_nat n + 77).
Proof. replace (2 * (2 * n + 3) + 3)%nat with (S (Pnx n)) by (unfold Pnx; lia). rewrite (psiO_R _ HR2). unfold Pnx. lia. Qed.
Theorem uEcQ_R : Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * n + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * n + 3) + 3)) = 4.
Proof. replace (2 * (2 * n + 3) + 3)%nat with (S (Pnx n)) by (unfold Pnx; lia). rewrite uE_zero, (cQ_R _ HR2). reflexivity. Qed.
Theorem cOv_R : lin3m2_ahalf.cOv (2 * S n + 2) = 4%nat.
Proof.
  pose proof (cOv_gen (2 * n + 3)) as E. replace (S (2 * n + 3)) with (2 * S n + 2)%nat in E by lia.
  rewrite (proj1 (proj2 HC)) in E. replace (2 * S n + 2)%nat with (2 * n + 4)%nat in E |- * by lia.
  rewrite (proj1 (proj2 (proj2 HC))) in E. lia.
Qed.
Theorem psiE0_R : psi (FE (2 * S n + 2) tE) 0 = - (14 * Z.of_nat n + 36).
Proof. replace (2 * S n + 2)%nat with (S (2 * n + 3)) by lia. rewrite psiE_gen. rewrite (proj1 (proj2 HC)). lia. Qed.
Theorem OGPE_R : OGc (S n) (KR n) true - PEc (S n) (KR n) true = 8 * Z.of_N (LpN n) + 11 * Z.of_nat n + 42.
Proof.
  pose proof (EzR n HR) as E. rewrite (UK_R n HR) in E. pose proof (KR_R n HR) as EK. pose proof (L_A n HR) as EL.
  set (og := OGc (S n) (KR n) true) in *. set (pe := PEc (S n) (KR n) true) in *. clearbody og pe.
  rewrite EK in E. clear EK. revert E EL. generalize (4 ^ Z.of_nat n), (Z.of_N (LpN n)). intros a l E EL. lia.
Qed.
Theorem CON_R : 3 * CONL n = 54 * Z.of_nat n + 39 - 48 * 4 ^ Z.of_nat (S n) - 8 * 4 ^ Z.of_nat (S (2 * n + 3)) + 2 * 4 ^ Z.of_nat (S (2 * n + 4)).
Proof.
  unfold CONL, CONa. rewrite OGPE_R, ccU_R, psiO0_R, uEcQ_R, cOv_R, psiE0_R.
  rewrite (KR_R n HR), (UK_R n HR), !pow4_L. lia.
Qed.
Theorem land_next_R c : exists t,
  AP (Pnx n) - (4 + CONL n + 10 * c - 3) = 10 * (AP n - (c - 3)) + 40 + 4 ^ Z.of_nat (S n) * t.
Proof.
  pose proof CON_R as EC. rewrite (AP_R _ HR2), (AP_R _ HR).
  pose proof (pow4_L (Pnx n)) as E1. pose proof (pow4_L n) as E0.
  assert (D1 : exists t1, 4 ^ Z.of_nat (S (Pnx n)) = 4 ^ Z.of_nat (S n) * t1).
  { exists (4 ^ (Z.of_nat (S (Pnx n)) - Z.of_nat (S n))). rewrite <- Z.pow_add_r by (unfold Pnx; lia). f_equal. lia. }
  assert (D2 : exists t2, 4 ^ Z.of_nat (S (2 * n + 3)) = 4 ^ Z.of_nat (S n) * t2).
  { exists (4 ^ (Z.of_nat (S (2 * n + 3)) - Z.of_nat (S n))). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (D3 : exists t3, 4 ^ Z.of_nat (S (2 * n + 4)) = 4 ^ Z.of_nat (S n) * t3).
  { exists (4 ^ (Z.of_nat (S (2 * n + 4)) - Z.of_nat (S n))). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  destruct D1 as [t1 D1]. destruct D2 as [t2 D2]. destruct D3 as [t3 D3].
  assert (H3 : exists s, 6 * t1 - 12 + 8 * t2 - 2 * t3 = 3 * s).
  { assert (Hm : (4 ^ Z.of_nat (S n) * (6 * t1 - 12 + 8 * t2 - 2 * t3)) mod 3 = 0).
    { replace (4 ^ Z.of_nat (S n) * (6 * t1 - 12 + 8 * t2 - 2 * t3))
        with (3 * (2 * 4 ^ Z.of_nat (S (Pnx n)) - 4 * 4 ^ Z.of_nat (S n)) + 3 * (4 ^ Z.of_nat (S (2 * n + 4)))
              + (8 * 4 ^ Z.of_nat (S (2 * n + 3)) - 5 * 4 ^ Z.of_nat (S (2 * n + 4)))) by (rewrite D1, D2, D3; ring).
      replace (Z.of_nat (S (2 * n + 4))) with (Z.of_nat (S (2 * n + 3)) + 1) by lia. rewrite Z.pow_add_r by lia.
      replace (3 * (2 * 4 ^ Z.of_nat (S (Pnx n)) - 4 * 4 ^ Z.of_nat (S n)) + 3 * (4 ^ Z.of_nat (S (2 * n + 3)) * 4 ^ 1) +
               (8 * 4 ^ Z.of_nat (S (2 * n + 3)) - 5 * (4 ^ Z.of_nat (S (2 * n + 3)) * 4 ^ 1)))
        with ((2 * 4 ^ Z.of_nat (S (Pnx n)) - 4 * 4 ^ Z.of_nat (S n) + 4 ^ Z.of_nat (S (2 * n + 3)) * 4 - 4 * 4 ^ Z.of_nat (S (2 * n + 3))) * 3) by ring.
      apply Z_mod_mult. }
    assert (H4 : 4 ^ Z.of_nat (S n) mod 3 = 1).
    { rewrite pow4_L. replace (3 * Z.of_N (LpN n) + 1) with (1 + Z.of_N (LpN n) * 3) by ring. rewrite Z_mod_plus_full. reflexivity. }
    rewrite Z.mul_mod, H4, Z.mul_1_l, Z.mod_mod in Hm by lia.
    exists ((6 * t1 - 12 + 8 * t2 - 2 * t3) / 3). pose proof (Z.div_mod (6 * t1 - 12 + 8 * t2 - 2 * t3) 3 ltac:(lia)). lia. }
  destruct H3 as [s Hs]. exists s.
  rewrite D2, D3 in EC. rewrite D1 in E1.
  assert (E : 3 * (6 * Z.of_N (LpN (Pnx n)) - 3 * Z.of_nat (Pnx n) - 10 - (4 + CONL n + 10 * c - 3)) =
              3 * (10 * (6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10 - (c - 3)) + 40 + 4 ^ Z.of_nat (S n) * s)).
  { replace (3 * (10 * (6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10 - (c - 3)) + 40 + 4 ^ Z.of_nat (S n) * s))
      with (3 * (10 * (6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10 - (c - 3)) + 40) + 4 ^ Z.of_nat (S n) * (3 * s)) by ring.
    rewrite <- Hs. unfold Pnx in *.
    replace (Z.of_nat (4 * n + 8)) with (4 * Z.of_nat n + 8) by lia.
    revert EC E1 E0. generalize (CONL n), (Z.of_N (LpN (4 * n + 8))), (Z.of_N (LpN n)), (4 ^ Z.of_nat (S n)). clear.
    intros CN L1 L0 Q EC E1 E0.
    replace (Q * (6 * t1 - 12 + 8 * t2 - 2 * t3)) with (6 * (Q * t1) - 12 * Q + 8 * (Q * t2) - 2 * (Q * t3)) by ring.
    lia. }
  lia.
Qed.
End Ch.
Theorem CON_PL ka i : (3 <= ka)%nat ->
  3 * CONL (PL ka i) = 54 * Z.of_nat (PL ka i) + 39 - 48 * 4 ^ Z.of_nat (S (PL ka i)) - 8 * 4 ^ Z.of_nat (S (2 * PL ka i + 3))
                       + 2 * 4 ^ Z.of_nat (S (2 * PL ka i + 4)).
Proof. intro Hk. exact (CON_R (PL ka i) (regPL ka i Hk) (chPL ka i Hk) (regPL ka (S i) Hk)). Qed.
End lin3e39_sz.

Module lin3e104_cst.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e17_law lin3e20_zone lin3e27_merge lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e39_sz
 lin3e102_model.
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
End lin3e104_cst.

Module lin3e212_cost.
(* the bill in closed form: one linear identity in a*a, a*r, a*n and a *)
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e17_law lin3e20_zone lin3e27_merge lin3e38_sz lin3e102_model lin3e104_cst.
Lemma bill_form n (HS:SzOK n) r : let a:=4^Z.of_nat n in
 1000000<=a /\ 0<=Z.of_nat n /\ 12*Z.of_nat n+4<=4*a /\ (exists L,3*L=4*a-1) /\ 4^Z.of_nat (PEof n)=256*(a*a) /\
 15*(128*a*r+PEc (S n) (KR n) true-psi (FE (PEof n) tE) 0)=1920*(a*r)+4096*(a*a)+5760*(a*Z.of_nat n)+7680*a+90*Z.of_nat n+104.
Proof.
 intro a. pose proof (proj1 HS) as HR. pose proof (proj1 HR) as Hn.
 replace (PEof n) with (2*S n+2)%nat by (unfold PEof;lia).
 rewrite <- (mPE_R n HS), <- (mpsiE0_R n HS). unfold mPE,mpsiE0. rewrite (mcK_R n HS). unfold a. clear a. set (p:=Z.of_nat n) in *.
 pose proof (cK_closed n) as EcK. pose proof (L_A n HR) as EL. pose proof (n_A n HR) as EN. pose proof (A_big n HR) as EB.
 assert (E1: 4 ^ Z.of_nat (2*S n+2) = 256 * (4 ^ p * 4 ^ p)).
 { replace (Z.of_nat (2*S n+2)) with (p+p+4) by (unfold p;lia). rewrite !Z.pow_add_r by (unfold p;lia). change (4^4) with 256. ring. }
 assert (E2 : 4 * 4 ^ (2 * p - 1) = 4 ^ p * 4 ^ p).
 { replace (4 ^ p * 4 ^ p) with (4 ^ (2 * p - 1 + 1)) by (rewrite <- Z.pow_add_r by (unfold p;lia); f_equal; unfold p;lia). rewrite Z.pow_add_r by (unfold p;lia). change (4 ^ 1) with 4. ring. }
 assert (E3 : 16 ^ Z.of_nat (S n) = 16 * (4 ^ p * 4 ^ p)).
 { change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by (unfold p;lia). replace (2 * Z.of_nat (S n)) with (p + p + 2) by (unfold p;lia). rewrite !Z.pow_add_r by (unfold p;lia). change (4 ^ 2) with 16. ring. }
 assert (E4 : 4 ^ Z.of_nat (S n) = 4 * 4 ^ p) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by (unfold p;lia); reflexivity).
 rewrite E3,E4 in EcK. assert (EKC : mK p + mCw p = 12 * Z.of_N (LpN n) - 12 * p - 20) by (unfold mK, mCw,p; rewrite mL_L; ring).
 rewrite EKC. fold p in EL,EN,EB,EcK. split;[exact EB|]. split;[unfold p;lia|]. split;[lia|]. split;[exists (Z.of_N (LpN n));lia|]. split;[exact E1|].
 lia.
Qed.
Lemma merge_floor n (HS:SzOK n) r : 0 <= r ->
 4 ^ Z.of_nat (PEof n) <
 128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) true - psi (FE (PEof n) tE) 0.
Proof.
 intro R. destruct (bill_form n HS r) as (A & P & Q & (L & EL) & E & F). cbv zeta in *. rewrite E. set (a:=4^Z.of_nat n) in *.
 pose proof (Z.mul_nonneg_nonneg a r ltac:(lia) R). pose proof (Z.mul_nonneg_nonneg a _ ltac:(lia) P). pose proof (Z.mul_nonneg_nonneg a a ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e212_cost.

Module lin3e214_ceiling.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e20_zone lin3e27_merge lin3e38_sz lin3e104_cst lin3e38_lvk lin3e212_cost.
Lemma tight_ceiling n (HS:SzOK n) r : (5<=n)%nat -> 4*r <= 4^Z.of_nat n ->
 4*(128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) true - psi (FE (PEof n) tE) 0)
   < 5 * 4 ^ Z.of_nat (PEof n).
Proof.
 intros N5 R. pose proof (p4_lin n N5) as Lin. destruct (bill_form n HS r) as (A & P & Q & (L & EL) & E & F). cbv zeta in *. rewrite E. set (a:=4^Z.of_nat n) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) R). pose proof (Z.mul_le_mono_nonneg_r _ _ a ltac:(lia) A).
 assert (60*Z.of_nat n<=a) by lia. pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) H1). lia.
Qed.
Lemma ceiling n (HS:SzOK n) r : (5<=n)%nat -> 4*r <= 4^Z.of_nat n ->
 2*(128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) true - psi (FE (PEof n) tE) 0)
   < 3 * 4 ^ Z.of_nat (PEof n).
Proof. intros N5 R. pose proof (tight_ceiling n HS r N5 R). pose proof (Z.pow_nonneg 4 (Z.of_nat (PEof n)) ltac:(lia)). lia. Qed.
End lin3e214_ceiling.

Module lin3e449_band.
Import lin3e35_cst lin3t_round lin3b1_jump lin3r13_psi lin3e35_kap lin3e20_zone lin3e214_ceiling lin3e104_cst lin3e27_merge lin3e35_size lin3e9_unit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high_ceiling ka (K:(3<=ka)%nat) t :
 let P:=PK ka in
 4*t<=6*4^Z.of_nat P ->
 128*4^Z.of_nat P*t+PEc (S P) (KR P) true-psi (FE (PEof P) tE) 0 <
 3*4^Z.of_nat (PEof P).
Proof.
 intros P H.
 assert (E:4^Z.of_nat (PEof P)=256*(4^Z.of_nat P*4^Z.of_nat P)).
 { replace (Z.of_nat (PEof P)) with (Z.of_nat P+Z.of_nat P+4) by (unfold PEof;lia).
   rewrite !Z.pow_add_r by lia. change (4^4) with 256. ring. }
 assert (M:0<=4^Z.of_nat P) by (apply Z.pow_nonneg;lia).
 pose proof (ceiling P (szPL ka 0 K) 0 ltac:(pose proof (P_ge ka K);unfold P;lia) M) as B.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ M H) as R.
 rewrite E in B |- *. set (a:=4^Z.of_nat P) in *.
 replace (a*(4*t)) with (4*(a*t)) in R by ring.
 replace (a*(6*a)) with (6*(a*a)) in R by ring.
 replace (128*a*t) with (128*(a*t)) by ring. lia.
Qed.
End lin3e449_band.

Module lin3e239_charge.
Import lin3b1_jump lin3e9_unit lin3e27_merge lin3e38_lvk lin3e38_sz lin3e39_sz.
Lemma charge_limits n : RegSz n ->
 let a:=4^Z.of_nat n in
 200*(a*a)<=PEc (S n) (KR n) true<=1024*(a*a).
Proof.
 intros R a. pose proof (proj1 R) as N0.
 pose proof (A_big _ R) as A. pose proof (L_A _ R) as L.
 pose proof (lin3e38_lvk.p4_lin n ltac:(lia)) as B.
 pose proof (lin3e17_law.cK_closed n) as C.
 assert (D:4*4^Z.of_nat (2*S n-3)=a*a).
 { unfold a. change 4 with (4^1) at 1. rewrite <- !Z.pow_add_r by lia. f_equal. lia. }
 assert (E:16^Z.of_nat (S n)=16*(a*a)).
 { unfold a. change 16 with (4*4) at 1. rewrite Z.pow_mul_l,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 rewrite E,Nat2Z.inj_succ,Z.pow_succ_r in C by lia.
 split.
 - pose proof (OG_R _ R) as O. pose proof (OGPE_R _ R). fold a in A,L,B,O.
   assert (J:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
 - unfold PEc. replace (S n-1)%nat with n by lia. rewrite (KR_R _ R),(Cw_R _ R).
 change (Z.of_nat (hdd true)) with 0. fold a in A,L,B,C |- *.
 assert (M:0<=a*(24*Z.of_N (LpN n)-9*Z.of_nat n-4+(-12*Z.of_N (LpN n)-3*Z.of_nat n-16)))
   by (apply Z.mul_nonneg_nonneg;lia).
 lia.
Qed.
End lin3e239_charge.
