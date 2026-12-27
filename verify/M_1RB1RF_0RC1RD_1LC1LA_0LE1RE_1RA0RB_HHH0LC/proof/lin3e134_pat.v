From L3 Require Import e83_to_e89_tokj e89_to_e701_range e94_to_e134_era.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e94_reg lin3e134_tok.
Import lin3e92_inv lin3e94_reg lin3e134_tok lin3e134_era.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cB (c x : Z) (a : nat) : bool := 7395 * c * 1021 ^ Z.of_nat a <? 2 ^ x.
Definition bB (c x : Z) (a : nat) : bool := 236640 * c * 1021 ^ Z.of_nat a <? 2 ^ x.
Definition fB (c x : Z) (a : nat) : bool := 2 ^ (x + 2) <=? 22185 * c * 1021 ^ Z.of_nat a.
Definition dep (c x : Z) (a : nat) : Z := (x - Elean (2 ^ (x + 2) - 22185 * c * 1021 ^ Z.of_nat a) + 1) / 2.
Definition vS (c PKz x : Z) (a : nat) : option nat := if fB c x a then None else Some (Z.to_nat (PKz - dep c x a)).
Lemma cmp_lt K c s p : 0 < K * c -> 0 <= s -> 0 <= p -> (K * (c * 2 ^ s) < 2 ^ p <-> K * c < 2 ^ (p - s)).
Proof.
  intros Hc Hs Hp. assert (H2 : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.le_gt_cases s p) as [L|G].
  - replace (2 ^ p) with (2 ^ (p - s) * 2 ^ s) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    replace (K * (c * 2 ^ s)) with (K * c * 2 ^ s) by ring. symmetry. apply Z.mul_lt_mono_pos_r. exact H2.
  - rewrite (Z.pow_neg_r 2 (p - s)) by lia.
    assert (X : 2 ^ p < 2 ^ s) by (apply Z.pow_lt_mono_r; lia).
    assert (X2 : 1 * 2 ^ s <= K * c * 2 ^ s) by (apply Z.mul_le_mono_nonneg_r; lia). split; intro H; lia.
Qed.
Lemma cmp_le K c s p : 0 < K * c -> 0 <= s -> 0 <= p -> (4 * 2 ^ p <= K * (c * 2 ^ s) <-> 2 ^ (p - s + 2) <= K * c).
Proof.
  intros Hc Hs Hp. assert (H2 : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  replace (4 * 2 ^ p) with (2 ^ (p + 2)) by (rewrite Z.pow_add_r by lia; change (2 ^ 2) with 4; ring).
  destruct (Z.le_gt_cases s (p + 2)) as [L|G].
  - replace (2 ^ (p + 2)) with (2 ^ (p - s + 2) * 2 ^ s) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    replace (K * (c * 2 ^ s)) with (K * c * 2 ^ s) by ring. symmetry. apply Z.mul_le_mono_pos_r. exact H2.
  - rewrite (Z.pow_neg_r 2 (p - s + 2)) by lia.
    assert (X : 2 ^ (p + 2) < 2 ^ s) by (apply Z.pow_lt_mono_r; lia).
    assert (X2 : 1 * 2 ^ s <= K * c * 2 ^ s) by (apply Z.mul_le_mono_nonneg_r; lia). split; intro H; lia.
Qed.
Lemma Elean_shift s d : 0 <= s -> 1 <= d -> Elean (2 ^ s * d) = s + Elean d.
Proof.
  intros Hs Hd. assert (H2 : 1 <= 2 ^ s) by (pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) Hs); lia).
  destruct (Z.eq_dec s 0) as [E0|N0]; [subst; change (2 ^ 0) with 1; rewrite Z.mul_1_l; lia|].
  assert (E2 : 2 ^ s = 2 * 2 ^ (s - 1)) by (replace s with (s - 1 + 1) at 1 by lia; rewrite Z.pow_add_r by lia; change (2 ^ 1) with 2; ring).
  assert (H3 : 1 <= 2 ^ (s - 1)) by (pose proof (Z.pow_pos_nonneg 2 (s - 1) ltac:(lia) ltac:(lia)); lia).
  unfold Elean. destruct (Z.eqb_spec d 1) as [E1|N1].
  - subst d. rewrite Z.mul_1_r. destruct (Z.eqb_spec (2 ^ s) 1) as [X|X]; [lia|].
    rewrite (Z.log2_unique (2 ^ s - 1) (s - 1)); [lia|lia|]. replace (Z.succ (s - 1)) with s by lia. lia.
  - destruct (Z.eqb_spec (2 ^ s * d) 1) as [X|X]; [nia|].
    pose proof (Z.log2_spec (d - 1) ltac:(lia)) as [L1 L2]. pose proof (Z.log2_nonneg (d - 1)) as L0. set (l := Z.log2 (d - 1)) in *.
    apply Z.log2_unique; [lia|]. replace (Z.succ (s + l)) with (s + Z.succ l) by lia. rewrite !Z.pow_add_r by lia.
    assert (Y1 : 2 ^ s * 2 ^ l <= 2 ^ s * (d - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (Y2 : 2 ^ s * d <= 2 ^ s * 2 ^ Z.succ l) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Section S.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation p := (pK ka).
Notation A := (2 ^ pK ka).
Notation c := (cqK ka).
Definition xiZ (i j : nat) : Z := p + 6 - 4 * Z.of_nat i + 8 * Z.of_nat (j - 2).
Lemma cq_pos : 0 < c. Proof. unfold cqK, uK. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma Yq_cs i j : Yq ka i j = 1479 * (c * 1021 ^ Z.of_nat (j - 2) * 2 ^ expZ i j).
Proof. unfold Yq, expZ. rewrite p2_pow. ring. Qed.
Lemma c1021_pos a : 0 < c * 1021 ^ Z.of_nat a.
Proof. pose proof cq_pos. pose proof (Z.pow_pos_nonneg 1021 (Z.of_nat a) ltac:(lia) ltac:(lia)). nia. Qed.
Lemma cross_small i j : 0 <= expZ i j -> (5 * Yq ka i j < A <-> 7395 * c * 1021 ^ Z.of_nat (j - 2) < 2 ^ xiZ i j).
Proof.
  intro He. rewrite Yq_cs. pose proof (c1021_pos (j - 2)) as Hc. pose proof (p_big ka Hk) as Hp.
  replace (5 * (1479 * (c * 1021 ^ Z.of_nat (j - 2) * 2 ^ expZ i j))) with (7395 * (c * 1021 ^ Z.of_nat (j - 2) * 2 ^ expZ i j)) by ring.
  rewrite (cmp_lt 7395 (c * 1021 ^ Z.of_nat (j - 2)) (expZ i j) p ltac:(clear - Hc;lia) He ltac:(clear - Hp;lia)).
  replace (p - expZ i j) with (xiZ i j) by (unfold xiZ, expZ; lia).
  replace (7395 * (c * 1021 ^ Z.of_nat (j - 2))) with (7395 * c * 1021 ^ Z.of_nat (j - 2)) by ring. reflexivity.
Qed.
Lemma band_small i j : 0 <= expZ i j -> (160 * Yq ka i j < A <-> 236640 * c * 1021 ^ Z.of_nat (j - 2) < 2 ^ xiZ i j).
Proof.
  intro He. rewrite Yq_cs. pose proof (c1021_pos (j - 2)) as Hc. pose proof (p_big ka Hk) as Hp.
  replace (160 * (1479 * (c * 1021 ^ Z.of_nat (j - 2) * 2 ^ expZ i j))) with (236640 * (c * 1021 ^ Z.of_nat (j - 2) * 2 ^ expZ i j)) by ring.
  rewrite (cmp_lt 236640 (c * 1021 ^ Z.of_nat (j - 2)) (expZ i j) p ltac:(lia) He ltac:(lia)).
  replace (p - expZ i j) with (xiZ i j) by (unfold xiZ, expZ; lia).
  replace (236640 * (c * 1021 ^ Z.of_nat (j - 2))) with (236640 * c * 1021 ^ Z.of_nat (j - 2)) by ring. reflexivity.
Qed.
Lemma full_small i j : 0 <= expZ i j -> (4 * A <= 15 * Yq ka i j <-> 2 ^ (xiZ i j + 2) <= 22185 * c * 1021 ^ Z.of_nat (j - 2)).
Proof.
  intro He. rewrite Yq_cs. pose proof (c1021_pos (j - 2)) as Hc. pose proof (p_big ka Hk) as Hp.
  replace (15 * (1479 * (c * 1021 ^ Z.of_nat (j - 2) * 2 ^ expZ i j))) with (22185 * (c * 1021 ^ Z.of_nat (j - 2) * 2 ^ expZ i j)) by ring.
  rewrite (cmp_le 22185 (c * 1021 ^ Z.of_nat (j - 2)) (expZ i j) p ltac:(clear - Hc;lia) He ltac:(clear - Hp;lia)).
  replace (p - expZ i j + 2) with (xiZ i j + 2) by (unfold xiZ, expZ; lia).
  replace (22185 * (c * 1021 ^ Z.of_nat (j - 2))) with (22185 * c * 1021 ^ Z.of_nat (j - 2)) by ring. reflexivity.
Qed.
Theorem bandT_small i j : (2 <= j)%nat -> expOK i j -> (bandT ka i j <-> bB c (xiZ i j) (j - 2) = true).
Proof. intros Hj He. rewrite (bandT_Y ka Hk i j Hj He), (band_small i j He). unfold bB. rewrite Z.ltb_lt. reflexivity. Qed.
Lemma crossB_s i j : 0 <= expZ i j -> crossB ka i j = cB c (xiZ i j) (j - 2).
Proof.
  intro He. unfold crossB, cB. pose proof (cross_small i j He) as H.
  destruct (Z.ltb_spec (5 * Yq ka i j) A), (Z.ltb_spec (7395 * c * 1021 ^ Z.of_nat (j - 2)) (2 ^ xiZ i j)); try reflexivity; lia.
Qed.
Lemma Klean_small i j : 0 <= expZ i j -> 15 * Yq ka i j < 4 * A ->
  KleanZ p (4 * A - 15 * Yq ka i j) = 2 * p + 2 - dep c (xiZ i j) (j - 2).
Proof.
  intros He HD. pose proof (p_big ka Hk) as Hp. pose proof (c1021_pos (j - 2)) as Hc.
  set (s := expZ i j) in *. set (x := xiZ i j).
  assert (Ex : x = p - s) by (unfold x, s, xiZ, expZ; lia).
  set (w := 22185 * c * 1021 ^ Z.of_nat (j - 2)).
  assert (EY : 15 * Yq ka i j = w * 2 ^ s) by (rewrite Yq_cs; unfold w; fold s; ring).
  assert (H2 : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  assert (Hw : 1 <= w) by (unfold w; lia).
  assert (Hs : s <= p + 2).
  { destruct (Z.le_gt_cases s (p + 2)) as [L|G]; [exact L|exfalso].
    assert (X : 2 ^ (p + 3) <= 2 ^ s) by (apply Z.pow_le_mono_r; lia).
    rewrite Z.pow_add_r in X by lia. change (2 ^ 3) with 8 in X.
    assert (X2 : 1 * 2 ^ s <= w * 2 ^ s) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (EA : 4 * A = 2 ^ s * 2 ^ (x + 2)).
  { rewrite <- Z.pow_add_r by lia. replace (s + (x + 2)) with (p + 2) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4. ring. }
  assert (ED : 4 * A - 15 * Yq ka i j = 2 ^ s * (2 ^ (x + 2) - w)) by (rewrite EA, EY; ring).
  assert (Hd : 1 <= 2 ^ (x + 2) - w).
  { assert (X : 0 < 2 ^ s * (2 ^ (x + 2) - w)) by lia. apply Z.mul_pos_cancel_l in X; lia. }
  rewrite ED. unfold KleanZ, dep. fold w. rewrite (Elean_shift s _ ltac:(lia) Hd).
  set (El := Elean (2 ^ (x + 2) - w)).
  replace (3 * p + 4 + (s + El)) with (- (x - El + 1) + 1 + (2 * p + 2) * 2) by lia.
  rewrite Z.div_add by lia.
  assert (X : forall t, (- t + 1) / 2 = - (t / 2)).
  { intro t. pose proof (Z.div_mod t 2 ltac:(lia)). pose proof (Z.mod_pos_bound t 2 ltac:(lia)).
    pose proof (Z.div_mod (- t + 1) 2 ltac:(clear - H0;lia)). pose proof (Z.mod_pos_bound (- t + 1) 2 ltac:(lia)). clear - Ex H0 H3 Hp Hs s x;lia. }
  rewrite X. lia.
Qed.
Lemma vdT_s i j : 0 <= expZ i j -> vdT ka i j = vS c (2 * p + 2) (xiZ i j) (j - 2).
Proof.
  intro He. unfold vdT, vS, fullB, fB. pose proof (full_small i j He) as H.
  destruct (Z.leb_spec (4 * A) (15 * Yq ka i j)), (Z.leb_spec (2 ^ (xiZ i j + 2)) (22185 * c * 1021 ^ Z.of_nat (j - 2))); try reflexivity; try lia.
  f_equal. unfold Klean. f_equal. apply Klean_small; [exact He|lia].
Qed.
End S.
