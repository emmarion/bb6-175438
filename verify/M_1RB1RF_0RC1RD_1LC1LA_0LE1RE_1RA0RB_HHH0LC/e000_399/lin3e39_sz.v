From L3 Require lin3d25_window lin3e16_child lin3m2_ahalf lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e9_inst lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e30_gen lin3e30_e2c lin3e35_kap lin3e35_cst lin3e35_hcr lin3e36_deb lin3e38_sz lin3e38_lvl lin3e38_k2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  intros Hk Hc1 Hc3 Hj E. pose proof (LpN_lin k) as Hl. rewrite LpN_S in Hj.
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
  intros Hk Hc1 Hc3 Hj E Hnb. pose proof (LpN_lin k) as Hl. rewrite LpN_S in Hj.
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
  assert (HK2 : (2 <= K)%nat) by (unfold K; lia).
  assert (Hi1 : (1 <= S i)%nat) by lia.
  assert (HKi : (S (S (S i)) <= S K)%nat) by (unfold K; lia).
  pose proof (tailE_room (S i) (S K) Hi1 HKi) as HR. replace (S i - 1)%nat with i in HR by lia.
  pose proof (tailE (S i) 4 Hi1 ltac:(lia) ltac:(lia) (S K) HKi) as T4.
  pose proof (tailE (S i) 5 Hi1 ltac:(lia) ltac:(lia) (S K) HKi) as T5.
  pose proof (tailE (S i) 6 Hi1 ltac:(lia) ltac:(lia) (S K) HKi) as T6.
  pose proof (nb_tailE (S i) Hi1 (S K) HKi) as TN.
  replace (S i - 1)%nat with i in T4, T5, T6, TN by lia.
  pose proof (LpN_lin i) as Hli.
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
