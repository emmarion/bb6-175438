From Coq Require Import Lia ZArith Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cz (l : Z) : Z := 348 + 120 * (3 * l + 1).
Definition Gz (l W E A : Z) : Z := 2 * cz l * W * E - 2 * W + cz l * A - 29 * l + 61.
Definition dz (l W : Z) : Z := 30 * W + 505 * (3 * l + 1) - 16.
Definition Czz (l W : Z) : Z := 2 * (W * W) - 3 * (23 * l + 4) - 11.
Definition Qz (l W E A : Z) : Z := 29 * Gz l W E A + 2 * dz l W + Czz l W - 2 * (W * W).
Lemma Gz_step l W E A : 16 * Gz l W E A + dz l W = Gz l W (16 * E) (16 * A + 3).
Proof. unfold Gz, dz, cz. ring. Qed.
Lemma Gz_div l W E A : 5 * A + 1 = E -> 15 * Gz l W E A + dz l W = 3 * cz l * E * (10 * W + 1).
Proof. intros <-. unfold Gz, dz, cz. ring. Qed.
Lemma Gz_divM l W E A f : 5 * A + 1 = E -> E = 64 * f * (3 * l + 1) ->
  15 * Gz l W E A + dz l W = 256 * (3 * l + 1) * (9 * f * (29 + 10 * (3 * l + 1)) * (10 * W + 1)).
Proof. intros HA HE. rewrite (Gz_div l W E A HA). rewrite HE. unfold cz. ring. Qed.
Lemma win_div l W W' E A T f g : 5 * A + 1 = E -> E = 64 * f * (3 * l + 1) -> W = 256 * (3 * l + 1) * W' ->
  15 * T + 16 = (160 + 256 * g) * (3 * l + 1) ->
  15 * (Czz l W - Gz l W E A - T) =
  256 * (3 * l + 1) * (30 * W' * (W + 1) - 9 * f * (29 + 10 * (3 * l + 1)) * (10 * W + 1) - g).
Proof.
  intros HA HE HW HT.
  assert (E1 : 15 * (Czz l W - Gz l W E A - T) = 15 * Czz l W + dz l W - (15 * Gz l W E A + dz l W) - 15 * T) by ring.
  rewrite E1, (Gz_divM l W E A f HA HE).
  replace (15 * T) with ((160 + 256 * g) * (3 * l + 1) - 16) by lia.
  unfold Czz, dz. rewrite HW at 1 3. ring.
Qed.
Lemma Qz_div l W E A T : 15 * (Qz l W E A - T) = 15 * (Czz l W - Gz l W E A - T) + 30 * (15 * Gz l W E A + dz l W) - 30 * (W * W).
Proof. unfold Qz. ring. Qed.
Lemma mod15 k X T t : 0 <= k -> 15 * (X - T) = 4 ^ k * t -> 0 <= T < 4 ^ k -> X mod 4 ^ k = T.
Proof.
  intros Hk H HT.
  assert (R : rel_prime (4 ^ k) 15).
  { apply rel_prime_sym. apply rel_prime_Zpower_r; [exact Hk|]. apply Zgcd_1_rel_prime. reflexivity. }
  assert (D : (4 ^ k | 15 * (X - T))) by (exists t; rewrite H; ring).
  apply (Gauss _ _ _ D) in R. destruct R as [s Hs].
  symmetry. apply (Zmod_unique X (4 ^ k) s T); [lia|]. lia.
Qed.
Lemma Gz_pos l W E A : 21 <= l -> 1 <= E -> 0 <= A -> 3 * l + 1 <= W -> 1 <= Gz l W E A.
Proof.
  intros Hl HE HA HW. unfold Gz, cz.
  assert (H1 : W * 1 <= W * E) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (H2 : 0 <= l * (W * E)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (H3 : 0 <= l * A) by (apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.
Lemma sz_gmax l W E A : 21 <= l -> 1 <= E -> 5 * A + 1 = E -> 256 * ((3 * l + 1) * E) <= W -> Gz l W E A <= Czz l W.
Proof.
  intros Hl HE HA HW. unfold Gz, Czz, cz.
  assert (W0 : 0 <= W) by lia.
  assert (H1 : 256 * ((3 * l + 1) * E) * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (H2 : 64 * (E * W) <= (3 * l + 1) * (E * W)) by (apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg|]; lia).
  assert (H3 : (3 * l + 1) * (5 * A + 1) = (3 * l + 1) * E) by (rewrite HA; reflexivity).
  assert (H4 : 64 * E <= (3 * l + 1) * E) by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.
Lemma sz_q l W E A : 21 <= l -> 1 <= E -> 5 * A + 1 = E -> 256 * ((3 * l + 1) * (16 * E)) <= W ->
  2 * Qz l W E A <= 5 * (W * W).
Proof.
  intros Hl HE HA HW. unfold Qz, Gz, Czz, dz, cz.
  assert (W0 : 0 <= W) by lia.
  assert (H1 : 256 * ((3 * l + 1) * (16 * E)) * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (H2 : 64 * (E * W) <= (3 * l + 1) * (E * W)) by (apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg|]; lia).
  assert (H3 : (3 * l + 1) * (5 * A + 1) = (3 * l + 1) * E) by (rewrite HA; reflexivity).
  assert (H4 : 64 * E <= (3 * l + 1) * E) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (H5 : 1024 * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.
Lemma Qz_pos l W E A : 21 <= l -> 0 <= W -> 0 <= Gz l W E A -> 0 <= Qz l W E A.
Proof. intros Hl HW HG. unfold Qz, Czz, dz. lia. Qed.
Lemma sz_fam l W E : 21 <= l -> 1 <= E -> 256 * ((3 * l + 1) * E) <= W -> (48 * (3 * l + 1) + 139 + 1) * E <= 4 * W.
Proof.
  intros Hl HE HW.
  assert (H4 : 64 * E <= (3 * l + 1) * E) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.
Lemma V_form l W E A X : 5 * A + 1 = E -> 5 * X + 5 * (64 * l + 27) + 1 = E ->
  6 * (23 * l + 4) + 14 + 2 * Gz l W E A = 4 * W * (cz l * E - 1) + (48 * (3 * l + 1) + 139) * E + X.
Proof.
  intros HA HX. assert (EX : X = A - 64 * l - 27) by lia. subst X. subst E. unfold Gz, cz. ring.
Qed.
Lemma V_formT l W E A T : 5 * A + 1 = E -> 5 * T + 5 * (64 * l + 27) + 1 = 6 * E ->
  6 * (23 * l + 4) + 14 + 2 * Gz l W E A = 4 * W * (cz l * E - 1) + (48 * (3 * l + 1) + 138) * E + T.
Proof.
  intros HA HX. assert (EX : T = E + A - 64 * l - 27) by lia. subst T. subst E. unfold Gz, cz. ring.
Qed.
Lemma fam_E2 l W : 2 * dz l W - 15 * (6 * (23 * l + 4) + 14) = 15 * (4 * W) + 15 * (64 * l + 27) + 3.
Proof. unfold dz. ring. Qed.
