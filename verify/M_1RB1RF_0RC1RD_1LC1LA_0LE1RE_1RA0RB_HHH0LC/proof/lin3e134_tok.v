From L3 Require Import e12_to_e17_bval e83_to_e89_tokj e92_to_e509_factor.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require lin3b1_jump.
Import lin3e83_law lin3e92_crossz lin3b1_jump.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition TA (A u z : Z) : Z :=
  128 * (A * A * A * (4 * A - 15 * (5 * z + 2))) - 96 * (A * A * (5 * z + 2)) + 4 * (A * (5 * z + 2)) + 24 * A + 64 * u + 21 + z.
Lemma pw_add p k : 0 <= p -> 0 <= k -> 2 ^ (p + k) = 2 ^ p * 2 ^ k.
Proof. intros. apply Z.pow_add_r; lia. Qed.
Lemma tokJ_TA ka i j z : (1 <= ka)%nat -> Yq ka i j = 5 * z + 2 -> tokJ ka i j = TA (2 ^ pK ka) (uK ka) z.
Proof.
  intros Hk E. rewrite (tokJ_5 ka i j z E). unfold Bq, TA. cbv zeta. rewrite !p2_pow.
  pose proof (pK_big ka Hk) as Hp. set (p := pK ka) in *.
  replace (4 * p + 9) with (p + p + p + p + 9) by (clear - p;lia). replace (p + 3) with (p + 3) by lia.
  replace (3 * p + 7) with (p + p + p + 7) by lia. replace (2 * p + 5) with (p + p + 5) by lia.
  rewrite !pw_add by lia. change (2 ^ 9) with 512. change (2 ^ 3) with 8. change (2 ^ 7) with 128. change (2 ^ 5) with 32.
  change (2 ^ 2) with 4. ring.
Qed.
Section Ar.
Variables A u z : Z.
Hypothesis HA : 1024 <= A.
Hypothesis Hu : 0 <= u <= A.
Hypothesis Hz : 0 <= z.
Notation Y := (5 * z + 2).
Notation D := (4 * A - 15 * Y).
Lemma ar_AA : 1024 * A <= A * A. Proof. nia. Qed.
Lemma ar_c : 1048576 * A <= A * A * A.
Proof. pose proof ar_AA. assert (X : 1024 * A * A <= A * A * A) by (apply Z.mul_le_mono_nonneg_r; lia). lia. Qed.
Lemma ar_5 : 16 * (A * Y) <= A * A * Y.
Proof. assert (X : 16 * (A * Y) <= A * (A * Y)) by (apply Z.mul_le_mono_nonneg_r; nia). lia. Qed.
Lemma ar_6 : 16 * Y <= A * Y. Proof. apply Z.mul_le_mono_nonneg_r; lia. Qed.
Lemma ar_7 : 0 <= A * Y. Proof. apply Z.mul_nonneg_nonneg; lia. Qed.
Lemma ar_lo k : A <= k * Y -> A * A * A <= k * (A * A * Y).
Proof. intro H. assert (X : A * A * A <= A * A * (k * Y)) by (apply Z.mul_le_mono_nonneg_l; nia). lia. Qed.
Lemma ar_hi k : k * Y <= A -> k * (A * A * Y) <= A * A * A.
Proof. intro H. assert (X : A * A * (k * Y) <= A * A * A) by (apply Z.mul_le_mono_nonneg_l; nia). lia. Qed.
Lemma ar_cross1 : 5 * Y + 1 <= A -> 128 * (A * A * A * A) + 27 <= TA A u z.
Proof.
  intro H. unfold TA. pose proof ar_AA as H1. pose proof ar_c as H2.
  assert (H3 : A * A * A * (4 * A - 15 * Y) >= A * A * A * (A + 3)) by (apply Z.le_ge, Z.mul_le_mono_nonneg_l; nia).
  pose proof (ar_hi 5 ltac:(lia)) as H4.
  pose proof ar_7 as H5.
  replace (A * A * A * (A + 3)) with (A * A * A * A + 3 * (A * A * A)) in H3 by ring.
  set (c4 := A * A * A * A) in *. set (c3 := A * A * A) in *. set (q := A * A * Y) in *. set (w := A * Y) in *.
  set (e := c3 * (4 * A - 15 * Y)) in *. lia.
Qed.
Lemma ar_cross2 : A <= 5 * Y -> TA A u z < 128 * (A * A * A * A) + 27.
Proof.
  intro H. unfold TA. pose proof ar_AA as H1. pose proof ar_c as H2.
  assert (H3 : A * A * A * (4 * A - 15 * Y) <= A * A * A * A) by (apply Z.mul_le_mono_nonneg_l; nia).
  pose proof (ar_lo 5 ltac:(lia)) as H4.
  pose proof ar_5 as H5.
  pose proof ar_6 as H6.
  set (c4 := A * A * A * A) in *. set (c3 := A * A * A) in *. set (q := A * A * Y) in *. set (w := A * Y) in *.
  set (e := c3 * (4 * A - 15 * Y)) in *. lia.
Qed.
Lemma ar_full1 : 4 * A <= 15 * Y -> TA A u z <= 14.
Proof.
  intro H. unfold TA. pose proof ar_AA as H1.
  assert (H3 : A * A * A * (4 * A - 15 * Y) <= 0) by (apply Z.mul_nonneg_nonpos; nia).
  pose proof ar_5 as H5.
  pose proof ar_6 as H6.
  assert (H7 : 4 * A <= 15 * (A * Y)) by nia.
  set (c3 := A * A * A) in *. set (q := A * A * Y) in *. set (w := A * Y) in *.
  set (e := c3 * (4 * A - 15 * Y)) in *. nia.
Qed.
Lemma ar_lean : A <= 5 * Y -> 1 <= D ->
  128 * (A * A * A * D) - 26 * (A * A * A) <= TA A u z <= 128 * (A * A * A * D) - 19 * (A * A * A).
Proof.
  intros H HD. unfold TA. pose proof ar_AA as H1. pose proof ar_c as H2.
  pose proof (ar_lo 5 ltac:(lia)) as H4.
  assert (H4' : 15 * (A * A * Y) <= 4 * (A * A * A)).
  { assert (X : A * A * (15 * Y) <= A * A * (4 * A)) by (apply Z.mul_le_mono_nonneg_l; nia). lia. }
  pose proof ar_5 as H5.
  pose proof ar_6 as H6.
  pose proof ar_7 as H7.
  set (c3 := A * A * A) in *. set (q := A * A * Y) in *. set (w := A * Y) in *.
  set (e := c3 * (4 * A - 15 * Y)) in *. lia.
Qed.
Lemma ar_band1 : 160 * Y + 1 <= A -> 500 * (A * A * A * A) + 6 <= TA A u z.
Proof.
  intro H. unfold TA. pose proof ar_AA as H1. pose proof ar_c as H2.
  assert (H3 : 32 * (A * A * A * (4 * A - 15 * Y)) >= A * A * A * (125 * A + 3)) by (rewrite Z.mul_assoc, (Z.mul_comm 32), <- Z.mul_assoc; apply Z.le_ge, Z.mul_le_mono_nonneg_l; nia).
  pose proof (ar_hi 160 ltac:(lia)) as H4.
  pose proof ar_7 as H5.
  replace (A * A * A * (125 * A + 3)) with (125 * (A * A * A * A) + 3 * (A * A * A)) in H3 by ring.
  set (c4 := A * A * A * A) in *. set (c3 := A * A * A) in *. set (q := A * A * Y) in *. set (w := A * Y) in *.
  set (e := c3 * (4 * A - 15 * Y)) in *. lia.
Qed.
Lemma ar_band2 : A <= 160 * Y -> TA A u z < 500 * (A * A * A * A) + 6.
Proof.
  intro H. unfold TA. pose proof ar_AA as H1. pose proof ar_c as H2.
  assert (H3 : 32 * (A * A * A * (4 * A - 15 * Y)) <= A * A * A * (125 * A)) by (rewrite Z.mul_assoc, (Z.mul_comm 32), <- Z.mul_assoc; apply Z.mul_le_mono_nonneg_l; nia).
  pose proof (ar_lo 160 ltac:(lia)) as H4.
  pose proof ar_5 as H5.
  pose proof ar_6 as H6.
  replace (A * A * A * (125 * A)) with (125 * (A * A * A * A)) in H3 by ring.
  set (c4 := A * A * A * A) in *. set (c3 := A * A * A) in *. set (q := A * A * Y) in *. set (w := A * Y) in *.
  set (e := c3 * (4 * A - 15 * Y)) in *. lia.
Qed.
End Ar.
Definition Elean (D : Z) : Z := if D =? 1 then -1 else Z.log2 (D - 1).
Definition KleanZ (p D : Z) : Z := (3 * p + 4 + Elean D) / 2.
Lemma Elean_spec D : 1 <= D -> -1 <= Elean D /\ 2 * D <= 2 ^ (Elean D + 2) /\ (D = 1 \/ (0 <= Elean D /\ 2 ^ Elean D + 1 <= D)).
Proof.
  intro H. unfold Elean. destruct (Z.eqb_spec D 1) as [E|E].
  - subst. split; [lia|]. split; [|left; reflexivity]. reflexivity.
  - pose proof (Z.log2_spec (D - 1) ltac:(lia)) as [L1 L2]. pose proof (Z.log2_nonneg (D - 1)).
    split; [lia|]. split; [|right; split; lia].
    replace (Z.log2 (D - 1) + 2) with (Z.succ (Z.log2 (D - 1)) + 1) by (clear;lia). rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
Qed.
Lemma pow4_2 n : 0 <= n -> 4 ^ n = 2 ^ (2 * n).
Proof. intro H. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. reflexivity. Qed.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation p := (pK ka).
Notation A := (2 ^ pK ka).
Lemma p_big : 211 <= p. Proof. pose proof (pK_big ka ltac:(lia)). lia. Qed.
Lemma A_big : 1024 <= A /\ p < A.
Proof.
  pose proof p_big as Hp. split; [|apply Z.pow_gt_lin_r; lia].
  change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
Qed.
Lemma u_le : 0 <= uK ka <= A.
Proof. pose proof A_big as [_ H]. rewrite (uK_l ka ltac:(lia)). pose proof (pK_l ka). lia. Qed.
Lemma cap_A : capK ka = 128 * (A * A * A * A) + 27.
Proof.
  unfold capK. rewrite p2_pow. pose proof p_big. replace (4 * p + 7) with (p + p + p + p + 7) by lia.
  rewrite !pw_add by lia. change (2 ^ 7) with 128. ring.
Qed.
Definition expZ (i j : nat) : Z := 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Theorem cross_Y i j : (2 <= j)%nat -> 0 <= expZ i j -> (capK ka <= tokJ ka i j <-> 5 * Yq ka i j < A).
Proof.
  intros Hj He. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz). pose proof A_big as [HA _].
  rewrite (tokJ_TA ka i j z ltac:(lia) Ez), cap_A, Ez. split; intro H.
  - destruct (Z.lt_ge_cases (5 * (5 * z + 2)) A) as [L|G]; [exact L|].
    pose proof (ar_cross2 A (uK ka) z HA u_le Hz G). lia.
  - apply (ar_cross1 A (uK ka) z HA u_le Hz). lia.
Qed.
Theorem full_Y i j : (2 <= j)%nat -> 0 <= expZ i j -> (tokJ ka i j <= 14 <-> 4 * A <= 15 * Yq ka i j).
Proof.
  intros Hj He. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz). pose proof A_big as [HA _].
  rewrite (tokJ_TA ka i j z ltac:(lia) Ez), Ez. split; intro H.
  - destruct (Z.le_gt_cases (4 * A) (15 * (5 * z + 2))) as [L|G]; [exact L|].
    destruct (Z.le_gt_cases A (5 * (5 * z + 2))) as [L5|G5].
    + pose proof (ar_lean A (uK ka) z HA u_le Hz L5 ltac:(lia)) as [B1 _]. pose proof (ar_c A HA).
      assert (X : A * A * A * 1 <= A * A * A * (4 * A - 15 * (5 * z + 2))) by (apply Z.mul_le_mono_nonneg_l; (clear - G HA;nia)). lia.
    + pose proof (ar_cross1 A (uK ka) z HA u_le Hz ltac:(lia)). nia.
  - exact (ar_full1 A (uK ka) z HA u_le Hz H).
Qed.
Theorem band_Y i j : (2 <= j)%nat -> 0 <= expZ i j ->
  (500 * (A * A * A * A) + 6 <= tokJ ka i j <-> 160 * Yq ka i j < A).
Proof.
  intros Hj He. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz). pose proof A_big as [HA _].
  rewrite (tokJ_TA ka i j z ltac:(lia) Ez), Ez. split; intro H.
  - destruct (Z.lt_ge_cases (160 * (5 * z + 2)) A) as [L|G]; [exact L|].
    pose proof (ar_band2 A (uK ka) z HA u_le Hz G). lia.
  - apply (ar_band1 A (uK ka) z HA u_le Hz). lia.
Qed.
Definition Klean (i j : nat) : nat := Z.to_nat (KleanZ p (4 * A - 15 * Yq ka i j)).
Theorem lean_Y i j : (2 <= j)%nat -> 0 <= expZ i j -> A <= 5 * Yq ka i j -> 15 * Yq ka i j < 4 * A ->
  let K := Klean i j in
  2 * 4 ^ Z.of_nat (S K) + 27 <= tokJ ka i j /\ tokJ ka i j <= 24 * Z.of_N (LpN K) - 42 * Z.of_nat K - 319 /\
  3 * p + 2 <= 2 * Z.of_nat K /\ Z.of_nat K <= 2 * p + 1.
Proof.
  intros Hj He H5 H15 K. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz). pose proof A_big as [HA HpA]. pose proof p_big as Hp.
  unfold K, Klean. rewrite (tokJ_TA ka i j z ltac:(lia) Ez), Ez. rewrite Ez in H5, H15.
  set (D := 4 * A - 15 * (5 * z + 2)).
  assert (HD : 1 <= D) by (unfold D; lia).
  pose proof (ar_lean A (uK ka) z HA u_le Hz H5 HD) as [B1 B2]. fold D in B1, B2.
  destruct (Elean_spec D HD) as (E1 & E2 & E3). set (E := Elean D) in *.
  assert (EP : E <= p - 1).
  { assert (X : 2 ^ (E + 2) <= 2 ^ (p + 1)); [|apply Z.pow_le_mono_r_iff in X; lia].
    destruct E3 as [E3|[E3 E4]].
    - unfold E, Elean. rewrite E3. cbn [Z.eqb Pos.eqb]. apply Z.pow_le_mono_r; lia.
    - unfold E, Elean. destruct (Z.eqb_spec D 1) as [X|X]; [apply Z.pow_le_mono_r; lia|].
      assert (L : Z.log2 (D - 1) < p) by (apply Z.log2_lt_pow2; unfold D; lia). apply Z.pow_le_mono_r; lia. }
  unfold KleanZ. fold E. set (KZ := (3 * p + 4 + E) / 2).
  assert (HK : 2 * KZ <= 3 * p + 4 + E <= 2 * KZ + 1) by (unfold KZ; pose proof (Z.div_mod (3 * p + 4 + E) 2 ltac:(clear;lia)); pose proof (Z.mod_pos_bound (3 * p + 4 + E) 2 ltac:(clear;lia)); (clear - E E1 H0 Hp;lia)).
  rewrite Z2Nat.id by lia. replace (Z.of_nat (S (Z.to_nat KZ))) with (KZ + 1) by lia.
  rewrite pow4_2 by lia.
  set (c3 := A * A * A) in *.
  assert (Ec3 : c3 = 2 ^ (3 * p)).
  { unfold c3. replace (3 * p) with (p + p + p) by lia. rewrite !pw_add by (clear - E E1 Hp;lia). reflexivity. }
  pose proof (ar_c A HA) as Hc. fold c3 in Hc.
  assert (Br : 2 ^ (3 * p + 7 + E) + 27 <= TA A (uK ka) z /\ TA A (uK ka) z <= 2 ^ (3 * p + 8 + E) - 19 * c3).
  { destruct E3 as [E3|[E3 E4]].
    - assert (EE : E = -1) by (unfold E, Elean; rewrite E3; reflexivity). rewrite EE.
      replace (3 * p + 7 + -1) with (3 * p + 6) by lia. replace (3 * p + 8 + -1) with (3 * p + 7) by lia.
      rewrite !pw_add by (clear - E E1 EE Hp;lia). rewrite <- Ec3. change (2 ^ 6) with 64. change (2 ^ 7) with 128. rewrite E3 in B1, B2. lia.
    - replace (3 * p + 7 + E) with (3 * p + E + 7) by lia. replace (3 * p + 8 + E) with (3 * p + (E + 2) + 6) by lia.
      rewrite !pw_add by (clear - E E1 E3 Hp;lia). rewrite <- Ec3. change (2 ^ 7) with 128. change (2 ^ 6) with 64.
      assert (X1 : c3 * (2 ^ E + 1) <= c3 * D) by (apply Z.mul_le_mono_nonneg_l; (clear - D E E1 E4 HA Hp c3;lia)).
      assert (E2' : 2 * D <= 4 * 2 ^ E) by (rewrite Z.pow_add_r in E2 by (clear - E E3;lia); change (2 ^ 2) with 4 in E2; (clear - D E E2;lia)).
      assert (X2 : c3 * (2 * D) <= c3 * (4 * 2 ^ E)) by (apply Z.mul_le_mono_nonneg_l; (clear - D E E1 E2' HA Hp c3;lia)).
      change (2 ^ 2) with 4. lia. }
  destruct Br as [Br1 Br2].
  assert (M1 : 2 ^ (2 * (KZ + 1)) * 2 <= 2 ^ (3 * p + 7 + E)).
  { replace (2 ^ (2 * (KZ + 1)) * 2) with (2 ^ (2 * (KZ + 1) + 1)) by (rewrite Z.pow_add_r by (clear - E E1 Hp KZ;lia); reflexivity). apply Z.pow_le_mono_r; lia. }
  assert (M2 : 2 ^ (3 * p + 8 + E) <= 8 * 2 ^ (2 * (KZ + 1))).
  { replace (8 * 2 ^ (2 * (KZ + 1))) with (2 ^ (2 * (KZ + 1) + 3)) by (rewrite Z.pow_add_r by (clear - E E1 Hp KZ;lia); change (2 ^ 3) with 8; ring). apply Z.pow_le_mono_r; lia. }
  pose proof (lin3e17_law.LpN_Z (Z.to_nat KZ)) as EL. replace (Z.of_nat (S (Z.to_nat KZ))) with (KZ + 1) in EL by (clear - E E1 Hp KZ;lia).
  rewrite pow4_2 in EL by (clear - E E1 Hp KZ;lia).
  split; [(clear - Br1 E E1 Hp KZ M1;lia)|]. split; [|(clear - E E1 EP Hp KZ;lia)]. clear - Br2 D E E1 E3 EL EP HA Hc Hp HpA KZ M2 c3;lia.
Qed.
Lemma Yq_i2 i j : 0 <= expZ i j -> Yq ka (i + 2) j = 256 * Yq ka i j.
Proof.
  unfold expZ. intro He. unfold Yq. rewrite !p2_pow.
  replace (4 * Z.of_nat (i + 2) - 6 - 8 * Z.of_nat (j - 2)) with (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) + 8) by lia.
  rewrite pw_add by lia. change (2 ^ 8) with 256. ring.
Qed.
Lemma Yq_j1 i j : (2 <= j)%nat -> 0 <= expZ i (S j) -> 256 * Yq ka i (S j) = 1021 * Yq ka i j.
Proof.
  unfold expZ. intros Hj He. unfold Yq. rewrite !p2_pow.
  replace (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) with (4 * Z.of_nat i - 6 - 8 * Z.of_nat (S j - 2) + 8) by lia.
  rewrite pw_add by lia. change (2 ^ 8) with 256.
  replace (Z.of_nat (S j - 2)) with (Z.of_nat (j - 2) + 1) by lia. rewrite Z.pow_add_r by lia. ring.
Qed.
Lemma Yq_pos i j : (2 <= j)%nat -> 0 <= expZ i j -> 2 <= Yq ka i j.
Proof. intros Hj He. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz). lia. Qed.
End K.
