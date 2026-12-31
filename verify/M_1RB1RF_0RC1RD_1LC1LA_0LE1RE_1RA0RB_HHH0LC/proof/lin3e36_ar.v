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
Lemma Gz_pos l W E A : 21 <= l -> 1 <= E -> 0 <= A -> 3 * l + 1 <= W -> 1 <= Gz l W E A.
Proof.
  intros Hl HE HA HW. unfold Gz, cz.
  assert (H1 : W * 1 <= W * E) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (H2 : 0 <= l * (W * E)) by (apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.
Lemma sz_gmax l W E A : 21 <= l -> 1 <= E -> 5 * A + 1 = E -> 256 * ((3 * l + 1) * E) <= W -> Gz l W E A <= Czz l W.
Proof.
  intros Hl HE HA HW. unfold Gz, Czz, cz.
  assert (W0 : 0 <= W) by lia.
  assert (H1 : 256 * ((3 * l + 1) * E) * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (H2 : 64 * (E * W) <= (3 * l + 1) * (E * W)) by (apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg|]; lia).
  lia.
Qed.
Lemma sz_q l W E A : 21 <= l -> 1 <= E -> 5 * A + 1 = E -> 256 * ((3 * l + 1) * (16 * E)) <= W ->
  2 * Qz l W E A <= 5 * (W * W).
Proof.
  intros Hl HE HA HW. unfold Qz, Gz, Czz, dz, cz.
  assert (W0 : 0 <= W) by lia.
  assert (H1 : 256 * ((3 * l + 1) * (16 * E)) * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (H2 : 64 * (E * W) <= (3 * l + 1) * (E * W)) by (apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg|]; lia).
  lia.
Qed.
Lemma Qz_pos l W E A : 21 <= l -> 0 <= W -> 0 <= Gz l W E A -> 3 <= Qz l W E A.
Proof. intros Hl HW HG. unfold Qz, Czz, dz. lia. Qed.
