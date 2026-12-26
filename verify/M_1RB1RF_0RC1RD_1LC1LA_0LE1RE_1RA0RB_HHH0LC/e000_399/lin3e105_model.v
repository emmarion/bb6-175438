From Coq Require Import Lia.
From L3 Require Import lin3e83_law.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pow16 k : 0 <= k -> exists s, 16 ^ k = 1 + 15 * s.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [s E]. exists (16 * s + 1).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow1021 k : 0 <= k -> exists z, 1021 ^ k = 1 + 60 * z.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [z E]. exists (1021 * z + 17).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow4_3 k : 0 <= k -> exists v, 4 ^ k = 1 + 3 * v.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [v E]. exists (4 * v + 1).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow16_12 k : 1 <= k -> exists s, 16 ^ k = 4 + 12 * s.
Proof.
  intro H. destruct (pow16 (k - 1) ltac:(lia)) as [s E]. exists (1 + 20 * s).
  replace k with (Z.succ (k - 1)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Theorem tokJ_m12 ka i j : (2 <= j)%nat -> 8 * Z.of_nat (j - 2) <= 4 * Z.of_nat i - 6 -> tokJ ka i j mod 12 = 11.
Proof.
  intros Hj He. unfold tokJ, Yq, cqK, uK. rewrite !p2_pow.
  assert (Hp : 0 <= pK ka) by (unfold pK; lia). set (p := pK ka) in *.
  set (m := Z.of_nat i - 2 - 2 * Z.of_nat (j - 2)). assert (Hm : 0 <= m) by (unfold m; lia).
  replace (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) with (2 + 4 * m) by (unfold m; lia).
  replace (4 * p + 9) with (1 + 4 * (p + 2)) by lia.
  rewrite !Z.pow_add_r, !Z.pow_mul_r by lia. change (2 ^ 4) with 16. change (2 ^ 2) with 4. change (2 ^ 1) with 2. change (2 ^ 3) with 8.
  destruct (pow16 m Hm) as [s Es], (pow16_12 (p + 2) ltac:(lia)) as [s1 Es1], (pow1021 (Z.of_nat (j - 2)) ltac:(lia)) as [z Ez],
           (pow4_3 (Z.of_nat ka) ltac:(lia)) as [v Ev].
  rewrite Es, Es1, Ez, Ev. generalize (Bq ka). intro Bb. assert (H2 : 0 <= 2 ^ p) by (apply Z.pow_nonneg; lia). revert H2. generalize (2 ^ p). intros w Hw.
  replace (1479 * (87 + 30 * (1 + 3 * v)) * (1 + 60 * z) * (4 * (1 + 15 * s)))
    with (692172 + 60 * (8874 * v + 692172 * z + 173043 * s + 532440 * v * z + 133110 * v * s + 10382580 * z * s + 7986600 * v * z * s)) by ring.
  generalize (8874 * v + 692172 * z + 173043 * s + 532440 * v * z + 133110 * v * s + 10382580 * z * s + 7986600 * v * z * s). intro y.
  replace ((692172 + 60 * y) * Bb) with (12 * ((57681 + 5 * y) * Bb)) by ring. generalize ((57681 + 5 * y) * Bb). intro yb.
  lia.
Qed.
