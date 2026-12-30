From Coq Require Import ZArith Lia Ring.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Section S.
Variables (cP X Fi a : Z) (odd : bool).
Definition P := cP * X.
Definition A := 3 * a + 1.
Definition p := 46 * a + 12.
Definition pZ := 2 * p + 3.
Definition f := 1024 * (P * P).
Definition d := 480 * P + 2020 * A - 16.
Definition G5 (j : Z) := 160 * P * (j * (480 * X + 348 * Fi)) + j * (480 * X + 348 * Fi) - 160 * P - 2020 * a - 668.
Definition K5 := 29 * G5 1 + 10 * d - 15 * pZ - 55.
Definition T5 := 110 * (f * f) - 30 * f * K5 + 50 * f + 285 * G5 1 + 75 * d + 900 * pZ + 3065.
Definition g75 := T5 - 30 * G5 256 - 675 * pZ - 2025.
Definition b3 := 2048 * (P * P) - 18 * p - 32.
Definition Y15 := if odd then 47040 * (P * P) - 167040 * (P * (4096 * Fi)) + 390 * P - 1044 * (4096 * Fi) + 1920 * a + 624
  else 3840 * (P * P) - 684195840 * (P * Fi) - 345600 * (P * a) - 112200 * P - 17104896 * Fi - 6720 * a - 2184.
Definition Iw15 := 4 * Y15 + 18 * G5 256 + 540 * p + 1770 - 7680 * (P * P).
Definition V15 := 16 * (64 * (P * P) * Iw15 - 32768 * (P * P * P * P) + 1920 * (P * P) - 22) + 240.
Definition I75 := 5 * V15 - g75 + 25 * b3.
Definition Yy := 1479 * (87 * Fi + 120 * X).
Definition Bq := 983040 * (P * P * P) + 6144 * (P * P) - 32 * P.
Definition c0 := 1280 * A + 103.
Definition H0 := 320 * 2097152 * (P * P * P * P) + 61440 * P - 5 * Yy * Bq + 64 * c0 + Yy - 640.
End S.
(* Bound the mixed terms of each degree by the next power of X.
   The same two inequalities suffice at degrees one, two and three. *)
Lemma scale c X Fi a : 1 <= c -> 1 <= Fi -> c * Fi <= X -> 0 <= a -> 3 * a + 1 <= X ->
  forall n, 0 <= n ->
  0 <= X^n /\ X^n <= X^n * Fi /\ c * (X^n * Fi) <= X^(Z.succ n) /\
  0 <= X^n * a /\ 3 * (X^n * a) <= X^(Z.succ n) /\ c * X^n <= X^(Z.succ n).
Proof.
  intros C F B A H n N. rewrite Z.pow_succ_r by lia.
  assert (P : 0 <= X^n) by (apply Z.pow_nonneg; lia).
  replace (c * (X^n * Fi)) with ((c * Fi) * X^n) by ring.
  replace (3 * (X^n * a)) with ((3 * a) * X^n) by ring.
  repeat split; try assumption.
  - rewrite <- (Z.mul_1_r (X^n)) at 1. apply Z.mul_le_mono_nonneg_l; lia.
  - apply Z.mul_le_mono_nonneg_r; lia.
  - apply Z.mul_nonneg_nonneg; lia.
  - apply Z.mul_le_mono_nonneg_r; lia.
  - apply Z.mul_le_mono_nonneg_r; nia.
Qed.
Definition qq (a : Z) : Z := 184 * a + 59.
(* The price minus the stack charge depends on the argument Y of
   the pass, with no separate terms for the two register prices. *)
Definition Fe X := 4096 * (P 16384 X * P 16384 X).
Definition De X := Fe X * Fe X.
Definition T225 X Fi a :=
  105 * De X - (36000 * a + 11550) * Fe X - 230400 * a - 83055
  + 15 * Y15 16384 X Fi a false - 135 * G5 16384 X Fi a 256
  - 3 * g75 16384 X Fi a - 12 * I75 16384 X Fi a false.
Ltac polyfin c X Fi a Hc HF HX Ha HA :=
  let bound := constr:(scale c X Fi a Hc HF HX Ha HA) in
  let M := fresh in let N := fresh in let O := fresh in
  pose proof (bound 1 ltac:(lia)) as M;
  pose proof (bound 2 ltac:(lia)) as N;
  pose proof (bound 3 ltac:(lia)) as O;
  cbv [Z.succ Z.add Pos.add Pos.succ] in M, N, O;
  rewrite Z.pow_1_r in M;
  assert (1 <= X /\ Fi <= X /\ a <= X) by (clear - HF HX Ha HA; lia);
  cbv [qq T225 De Fe I75 H0 V15 g75 T5 K5 G5 b3 Iw15 Y15 Yy Bq c0 f d pZ p A P];
  lia.

(* These low digits do not depend on the scale or parity. *)
Lemma residues C X Fi a : g75 C X Fi a mod 4 = 3 /\ b3 C X a mod 4 = 0.
Proof.
  cbv [g75 T5 K5 G5 b3 f d pZ p A P]. split;
  match goal with |- ?v mod 4 = _ =>
    pose proof (Z.div_mod v 4 ltac:(lia));
    pose proof (Z.mod_pos_bound v 4 ltac:(lia))
  end; lia.
Qed.
Section Odd.
Variables X Fi a : Z.
Hypothesis HF : 1 <= Fi.
Hypothesis HX : 16 * Fi <= X.
Hypothesis Ha : 0 <= a.
Hypothesis HA : 3 * a + 1 <= X.
Let Hc : 1 <= 16 := ltac:(lia).
Lemma o_ratio : let D := 16777216 * (P 65536 X * P 65536 X * P 65536 X * P 65536 X) in
  1000000 * (qq a + 1) <= D /\ 25 * b3 65536 X a + 900 * qq a <= g75 65536 X Fi a /\
  65 * (75 * D) <= 100 * I75 65536 X Fi a true /\ 100 * I75 65536 X Fi a true <= 67 * (75 * D) /\
  122 * (320 * D) <= 1000 * H0 65536 X Fi a /\ 1000 * H0 65536 X Fi a <= 123 * (320 * D) /\
  20 * 75 * H0 65536 X Fi a <= 1280 * I75 65536 X Fi a true.
Proof using HF HX Ha HA. polyfin 16 X Fi a Hc HF HX Ha HA. Qed.
End Odd.
Section Even.
Variables X Fi a : Z.
Hypothesis HF : 1 <= Fi.
Hypothesis HX : 64 * Fi <= X.
Hypothesis Ha : 0 <= a.
Hypothesis HA : 3 * a + 1 <= X.
Let Hc : 1 <= 64 := ltac:(lia).
Lemma e_ratio : let D := De X in
  1000000 * (qq a + 1) <= D /\ 25 * b3 16384 X a + 900 * qq a <= g75 16384 X Fi a /\
  75 * (16 * Fe X) <= g75 16384 X Fi a + 75 /\ 0 <= T225 X Fi a < 225 * D /\
  37 * (75 * D) <= 2000 * I75 16384 X Fi a false /\ 1000 * I75 16384 X Fi a false <= 29 * (75 * D) /\
  114 * (320 * D) <= 1000 * H0 16384 X Fi a /\ 1000 * H0 16384 X Fi a <= 116 * (320 * D) /\
  2 * (24000 * D) <= 10000 * (75 * H0 16384 X Fi a - 1280 * I75 16384 X Fi a false).
Proof using HF HX Ha HA. polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
End Even.
