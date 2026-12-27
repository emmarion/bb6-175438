From L3 Require Import e26_to_e485_digits e27_to_xv8_fall e33_to_e115_p10 e33_to_e36_yz e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e18_geo.
Import lin3e35_hcr lin3e83_law lin3e89_tokj lin3e89_climb lin3e92_crossz lin3e18_geo lin3e26_step lin3e26_chk.
From Coq Require Import Znumtheory Zpow_facts.
Import lin3e32_scal lin3e33_lean lin3e37_lean lin3e92_inv.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation rzT := lin3e92_inv.rzC.
Lemma expOK_anti i j j' : (j <= j')%nat -> expOK i j' -> expOK i j.
Proof. unfold expOK. lia. Qed.
Lemma expOK_up i j d : expOK i j -> expOK (i + d) j.
Proof. unfold expOK. lia. Qed.
Lemma expOK_22 i j : expOK i j -> expOK (i + 2) (S j).
Proof. unfold expOK. lia. Qed.
Lemma rzT_S ka i n : rzT ka i (S n) = rzT ka i n ++ [remT ka i (n + 2)].
Proof. unfold rzT. rewrite seq_S, map_app. cbn [map]. replace (2 + n)%nat with (n + 2)%nat by lia. reflexivity. Qed.
Lemma rzT_last ka i n : (1 <= n)%nat -> last (rzT ka i n) 0 = remT ka i (n + 1).
Proof.
  intro Hn. destruct n as [|n]; [lia|]. rewrite rzT_S, last_last. f_equal. lia.
Qed.
Lemma rzT_len ka i n : length (rzT ka i n) = n.
Proof. unfold rzT. rewrite length_map, length_seq. reflexivity. Qed.
Lemma rzT_ne ka i n : (1 <= n)%nat -> rzT ka i n <> [].
Proof. intros Hn E. apply (f_equal (@length Z)) in E. rewrite rzT_len in E. cbn in E. lia. Qed.
Section A.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation cr := (crK ka).
Notation K := (KKv ka).
Lemma Yq_i2 i j : (2 <= j)%nat -> expOK i j -> Yq ka (i + 2) j = 256 * Yq ka i j.
Proof.
  intros Hj He. unfold expOK in He. set (t := Z.of_nat i - 2 - 2 * Z.of_nat (j - 2)).
  assert (Ht : 0 <= t) by (unfold t; lia).
  rewrite (Yq_Y0 ka i j t Hj Ht) by (unfold t; lia).
  rewrite (Yq_Y0 ka (i + 2) j (t + 2) Hj ltac:(lia)) by (unfold t; lia).
  apply Y0_t. exact Ht.
Qed.
Lemma remT_f i j : (2 <= j)%nat -> expOK i j -> 256 * remT ka i j + cr = remT ka (i + 2) j.
Proof.
  intros Hj He. pose proof (vv_tok ka Hk i j Hj He) as V1.
  pose proof (vv_tok ka Hk (i + 2) j Hj (expOK_up i j 2 He)) as V2.
  rewrite (Yq_i2 i j Hj He) in V2. unfold vv in *. lia.
Qed.
Lemma remT_re i j : (2 <= j)%nat -> expOK i j -> reOf cr (remT ka i j) = remT ka (i + 2) (S j).
Proof.
  intros Hj He. symmetry. apply reOf_spec.
  rewrite (vv_tok ka Hk i j Hj He), (vv_tok ka Hk (i + 2) (S j) ltac:(lia) (expOK_22 i j He)), (Yq_next ka Hk i j Hj He). ring.
Qed.
Lemma rzT_geo i n : (1 <= n)%nat -> expOK i (n + 1) -> Geo cr (rzT ka i n).
Proof. intros Hn He. apply (geo_seq ka Hk); [lia|]. intros j Hj. apply (expOK_anti i j (n + 1)); [lia|exact He]. Qed.
Lemma rzT_f i n : (1 <= n)%nat -> expOK i (n + 1) -> map (fun r => 256 * r + cr) (rzT ka i n) = rzT ka (i + 2) n.
Proof.
  intros Hn He. unfold rzT. rewrite map_map. apply map_ext_in. intros j Hj. apply in_seq in Hj.
  apply remT_f; [lia|]. apply (expOK_anti i j (n + 1)); [lia|exact He].
Qed.
Lemma nx_grow i n : (1 <= n)%nat -> expOK i (n + 1) -> nextRs K cr (rzT ka i n) true = rzT ka (i + 2) (n + 1).
Proof.
  intros Hn He. rewrite (nextRs_map 0%nat 0 cr K _ true (rzT_geo i n Hn He) (rzT_ne ka i n Hn)).
  rewrite (rzT_f i n Hn He), (rzT_last ka i n Hn), (remT_re i (n + 1) ltac:(lia) He).
  replace (n + 1)%nat with (S n) by lia. rewrite rzT_S. do 3 f_equal. lia.
Qed.
Lemma T4_C i n : (1 <= n)%nat -> expOK i (n + 1) -> T4 cr (remT ka i (n + 1)) = remT ka (i + 8) (n + 3).
Proof.
  intros Hn He. unfold T4.
  rewrite (remT_re i (n + 1) ltac:(lia) He).
  rewrite (remT_f (i + 2) (S (n + 1)) ltac:(lia) ltac:(unfold expOK in *; lia)).
  rewrite (remT_re (i + 2 + 2) (S (n + 1)) ltac:(lia) ltac:(unfold expOK in *; lia)).
  rewrite (remT_f (i + 2 + 2 + 2) (S (S (n + 1))) ltac:(lia) ltac:(unfold expOK in *; lia)).
  f_equal; lia.
Qed.
Definition bandT (i j : nat) : Prop := 4 * (K + 6 - tokJ ka i j) <= 3 * (m4K ka - D0K ka).
Lemma bandT_rem i j : (2 <= j)%nat -> expOK i j -> (bandT i j <-> D0K ka + 4 * remT ka i j <= m4K ka).
Proof. intros Hj He. pose proof (tok_div3 ka Hk i j Hj He) as E. unfold bandT. lia. Qed.
End A.
Section B.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Theorem band_exp i j : (2 <= j)%nat -> expOK i j ->
  4 * Z.of_nat i + 2 * Z.of_nat j + 2 * Z.of_nat ka + 14 <= pK ka -> bandT ka i j.
Proof.
  intros Hj He Hcap. apply (bandT_rem ka Hk i j Hj He).
  pose proof (tok_div3 ka Hk i j Hj He) as E3. unfold expOK in He.
  destruct (Yq_form ka i j Hj He) as (z & Ez & Hz).
  rewrite (KR_val ka Hk), (tokJ_5 ka i j z Ez) in E3. rewrite <- Ez in E3. unfold KRv, Bq in E3. cbv zeta in E3.
  set (p := pK ka) in *. pose proof (lin3e92_crossz.pK_big ka ltac:(lia)) as Hp. fold p in Hp.
  set (e := 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) in *.
  set (n := Z.of_nat (j - 2)).
  assert (Hn : 0 <= n) by (unfold n; lia).
  assert (HY : Yq ka i j <= 2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e)).
  { unfold Yq. rewrite p2_pow. fold n e.
    assert (H1 : cqK ka <= 2 ^ (2 * Z.of_nat ka + 5)).
    { unfold cqK, uK. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. rewrite Z.pow_add_r by lia.
      assert (64 <= 2 ^ (2 * Z.of_nat ka)) by (change 64 with (2 ^ 6); apply (lin3e92_crossz.pow2_le ka Hk); lia). change (2 ^ 5) with 32. lia. }
    assert (H2 : 1021 ^ n <= 2 ^ (10 * n)).
    { rewrite Z.pow_mul_r by lia. change (2 ^ 10) with 1024. apply Z.pow_le_mono_l. lia. }
    assert (H3 : 0 < 2 ^ e) by (apply Z.pow_pos_nonneg; lia).
    assert (H4 : 0 < 1021 ^ n) by (apply Z.pow_pos_nonneg; lia).
    assert (H5 : 0 < cqK ka) by (unfold cqK, uK; assert (0 < 4 ^ Z.of_nat ka) by (apply Z.pow_pos_nonneg; lia); lia).
    replace (2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e)) with (2 ^ 11 * 2 ^ (2 * Z.of_nat ka + 5) * 2 ^ (10 * n) * 2 ^ e)
      by (rewrite <- !Z.pow_add_r by (clear - He Hk e n;lia); f_equal; ring).
    apply Z.mul_le_mono_nonneg_r; [lia|].
    apply Z.mul_le_mono_nonneg; [| |lia|exact H2].
    - apply Z.mul_nonneg_nonneg; lia.
    - apply Z.mul_le_mono_nonneg; [lia | change (2 ^ 11) with 2048; lia | lia | exact H1]. }
  assert (HY2 : 2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e) <= 2 ^ (p - 8)).
  { apply (lin3e92_crossz.pow2_le ka Hk); [lia|]. unfold e, n in *. lia. }
  rewrite !p2_pow in E3.
  set (w := 2 ^ (p - 8)) in *.
  assert (Hw1 : 1 <= w) by (unfold w; change 1 with (2 ^ 0); apply (lin3e92_crossz.pow2_le ka Hk); (clear - Hcap He Hj Hk Hp e p;lia)).
  assert (E1 : 2 ^ (3 * p + 7) = 2 ^ 31 * (w * w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by (first [clear - Hcap He Hj Hk Hp e p; lia | clear; lia | lia]). f_equal. ring. }
  assert (E2 : 2 ^ (2 * p + 5) = 2 ^ 21 * (w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by (first [clear - Hcap He Hj Hk Hp e p; lia | clear; lia | lia]). f_equal. ring. }
  assert (E4 : 2 ^ (p + 2) = 2 ^ 10 * w).
  { unfold w. rewrite <- !Z.pow_add_r by (first [clear - Hcap He Hj Hk Hp e p; lia | clear; lia | lia]). f_equal. ring. }
  assert (E5 : 4 ^ Z.of_nat (PK ka) = 2 ^ 36 * (w * w * w * w)).
  { unfold w, PK. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by (first [clear - Hcap He Hj Hk Hp e n p; lia | clear; lia | lia]). rewrite <- !Z.pow_add_r by (first [clear - Hcap He Hj Hk Hp e p; lia | clear; lia | lia]). f_equal. unfold p, pK. lia. }
  assert (H0 : 0 <= 2 ^ (p + 3)) by (apply Z.pow_nonneg; lia).
  rewrite E1, E2, E4 in E3. rewrite E5.
  set (Y := Yq ka i j) in *. assert (HYw : Y <= w) by (clear - HY HY2 Hcap He Hj Hk Hp Y e n p w; lia). assert (HY0 : 0 <= Y) by (clear - E4 Ez HY HY2 Hcap He Hj Hk Hp Hw1 Hz Y e n p w; lia).
  assert (Hu0 : 0 <= uK ka) by (rewrite (lin3e92_crossz.uK_l ka ltac:((clear - Hk; lia))); (clear - Hcap He Hj Hk Hp e n p; lia)).
  change (2 ^ 31) with 2147483648 in *. change (2 ^ 21) with 2097152 in *. change (2 ^ 10) with 1024 in *. change (2 ^ 36) with 68719476736.
  assert (W2 : w * 1 <= w * w) by (apply Z.mul_le_mono_nonneg_l; (clear - Hw1 w;lia)).
  assert (W3 : w * w * 1 <= w * w * w) by (apply Z.mul_le_mono_nonneg_l; (first [clear - E2 Ez HY0 Hw1 Y p w; lia | clear - Hw1 w; lia | lia])).
  assert (W4 : w * w * w * 1 <= w * w * w * w) by (apply Z.mul_le_mono_nonneg_l; (first [clear - E2 E4 Ez HY0 Hcap He Hj Hk Hp Hw1 Y e n p w; lia | clear - Hw1 w; lia | lia])).
  set (B := 15 * (2147483648 * (w * w * w)) + 3 * (2097152 * (w * w)) - 1024 * w) in *.
  assert (HB0 : 0 <= B) by (unfold B; (clear - E1 Ez HY HY0 HY2 Hcap He Hj Hk Hp W2 Y e n p w; lia)).
  assert (HYB : Y * B <= w * B) by (apply Z.mul_le_mono_nonneg_r; (clear - B HB0 HYw Y w;lia)).
  assert (EwB : w * B = 32212254720 * (w * w * w * w) + 6291456 * (w * w * w) - 1024 * (w * w)) by (unfold B; ring).
  assert (HPw : Z.of_nat (PK ka) <= w * w).
  { pose proof (Z.pow_gt_lin_r 2 (p - 8) ltac:((clear; lia)) ltac:((clear - Hcap He Hj Hk Hp e p; lia))) as G. fold w in G.
    assert (H16 : 16 <= w) by (unfold w; change 16 with (2 ^ 4); apply (lin3e92_crossz.pow2_le ka Hk); (first [clear - Hcap He Hj Hk Hp e p; lia | clear; lia | lia])).
    assert (H16w : 16 * w <= w * w) by (apply Z.mul_le_mono_nonneg_r; (clear - H16 Hw1 w;lia)).
    unfold PK. assert (Z.of_nat (2 * P0K ka + 2) = 2 * p + 2) by (unfold p, pK; lia). (clear - G H H16 H16w p w; lia). }
  clearbody B Y w. clear - E3 HYB EwB HPw W2 W3 W4 Hw1 Hu0 Hz H0 HY0 Hp.
  lia.
Qed.
End B.
