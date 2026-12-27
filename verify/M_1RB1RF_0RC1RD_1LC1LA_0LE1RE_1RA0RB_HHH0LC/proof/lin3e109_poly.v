From Coq Require Import ZArith Lia Ring.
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
Lemma g75_o X Fi a : g75 65536 X Fi a = 2108451041708794575595765760 * (X ^ 4) + (-13962340589390759618150400) * (X ^ 3 * Fi) + (-1385342429751253401600) * (X ^ 3) + (-1331552561701847040) * (X ^ 2 * Fi) + (-84442493013196800) * (X ^ 2 * a) + (-27261128157429760) * (X ^ 2) + (-26984683929600) * (X * Fi) + (-318122400) * (X) + (-2573460) * (Fi) + (-39900) * (a) + (-12925).
Proof. cbv [I75 H0 V15 g75 T5 K5 G5 b3 Iw15 Y15 Yy Bq c0 f d pZ p A P]. ring. Qed.
Lemma I75_o X Fi a : I75 65536 X Fi a true = 15399061562222813303852236800 * (X ^ 4) + (-3560396850294643702628352000) * (X ^ 3 * Fi) + (-468339176874442752000) * (X ^ 3) + (-339545903233970995200) * (X ^ 2 * Fi) + 37220253696000 * (X ^ 2) + 26984683929600 * (X * Fi) + 318122400 * (X) + 2573460 * (Fi) + 19200 * (a) + 6165.
Proof. cbv [I75 H0 V15 g75 T5 K5 G5 b3 Iw15 Y15 Yy Bq c0 f d pZ p A P]. ring. Qed.
Lemma H0_o X Fi a : H0 65536 X Fi a = 12133855782488654907430666240 * (X ^ 4) + (-178019842514732185131417600) * (X ^ 3 * Fi) + (-23416958843722137600) * (X ^ 3) + (-16977295161698549760) * (X ^ 2 * Fi) + 1861012684800 * (X ^ 2) + 1349234196480 * (X * Fi) + 4026709320 * (X) + 128673 * (Fi) + 245760 * (a) + 87872.
Proof. cbv [I75 H0 V15 g75 T5 K5 G5 b3 Iw15 Y15 Yy Bq c0 f d pZ p A P]. ring. Qed.
Lemma g75_e X Fi a : g75 16384 X Fi a = 8010452497148188515368960 * (X ^ 4) + (-218161571709230619033600) * (X ^ 3 * Fi) + (-21732067225318195200) * (X ^ 3) + (-83222035106365440) * (X ^ 2 * Fi) + (-5277655813324800) * (X ^ 2 * a) + (-1710799307407360) * (X ^ 2) + (-6746170982400) * (X * Fi) + (-82192800) * (X) + (-2573460) * (Fi) + (-39900) * (a) + (-12925).
Proof. cbv [I75 H0 V15 g75 T5 K5 G5 b3 Iw15 Y15 Yy Bq c0 f d pZ p A P]. ring. Qed.
Lemma I75_e X Fi a : I75 16384 X Fi a false = 2603066173101339102412800 * (X ^ 4) + (-55631200785853807853568000) * (X ^ 3 * Fi) + (-31128880624384868352000) * (X ^ 3 * a) + (-10146157401479734886400) * (X ^ 3) + (-91747989116745154560) * (X ^ 2 * Fi) + (-47498902319923200) * (X ^ 2 * a) + (-15427838190551040) * (X ^ 2) + 6746170982400 * (X * Fi) + 82192800 * (X) + 2573460 * (Fi) + 19200 * (a) + 6165.
Proof. cbv [I75 H0 V15 g75 T5 K5 G5 b3 Iw15 Y15 Yy Bq c0 f d pZ p A P]. ring. Qed.
Lemma H0_e X Fi a : H0 16384 X Fi a = 44520398247629731963863040 * (X ^ 4) + (-2781560039292690392678400) * (X ^ 3 * Fi) + (-1463559927732633600) * (X ^ 3) + (-1061080947606159360) * (X ^ 2 * Fi) + 465253171200 * (X ^ 2) + 337308549120 * (X * Fi) + 1006810440 * (X) + 128673 * (Fi) + 245760 * (a) + 87872.
Proof. cbv [I75 H0 V15 g75 T5 K5 G5 b3 Iw15 Y15 Yy Bq c0 f d pZ p A P]. ring. Qed.
Lemma mono cA X Fi a : 1 <= cA -> 1 <= Fi -> cA * Fi <= X -> 0 <= a -> 3 * a + 1 <= X ->
  cA * (X ^ 3 * Fi) <= X ^ 4 /\ 0 <= X ^ 3 * Fi /\ X ^ 3 <= X ^ 3 * Fi /\ 0 <= X ^ 3 /\ 0 <= X ^ 3 * a /\ 3 * (X ^ 3 * a) <= X ^ 4 /\
  0 <= X ^ 2 * Fi /\ cA * (X ^ 2 * Fi) <= X ^ 3 /\ 0 <= X ^ 2 * a /\ 3 * (X ^ 2 * a) <= X ^ 3 /\ 0 <= X ^ 2 /\ cA * X ^ 2 <= X ^ 3 /\
  0 <= X * Fi /\ cA * (X * Fi) <= X ^ 2 /\ 1 <= X /\ X <= X ^ 2 /\ Fi <= X /\ a <= X.
Proof.
  intros Hc HF HX Ha HA.
  assert (X1 : 1 <= X) by nia. assert (FX : Fi <= X) by nia. assert (CX : cA <= X) by nia.
  assert (X2 : 0 <= X ^ 2) by (apply Z.pow_nonneg; lia). assert (X3 : 0 <= X ^ 3) by (apply Z.pow_nonneg; lia).
  assert (E4 : X ^ 4 = X ^ 3 * X) by ring. assert (E3 : X ^ 3 = X ^ 2 * X) by ring. assert (E2 : X ^ 2 = X * X) by ring.
  assert (A1 : cA * (X ^ 3 * Fi) <= X ^ 4).
  { rewrite E4. replace (cA * (X ^ 3 * Fi)) with (X ^ 3 * (cA * Fi)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (A2 : X ^ 3 <= X ^ 3 * Fi).
  { rewrite <- (Z.mul_1_r (X ^ 3)) at 1. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (A3 : 0 <= X ^ 3 * a) by (apply Z.mul_nonneg_nonneg; lia).
  assert (A4 : 3 * (X ^ 3 * a) <= X ^ 4).
  { rewrite E4. replace (3 * (X ^ 3 * a)) with (X ^ 3 * (3 * a)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (A5 : 0 <= X ^ 2 * Fi) by (apply Z.mul_nonneg_nonneg; lia).
  assert (A6 : cA * (X ^ 2 * Fi) <= X ^ 3).
  { rewrite E3. replace (cA * (X ^ 2 * Fi)) with (X ^ 2 * (cA * Fi)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (A7 : 0 <= X ^ 2 * a) by (apply Z.mul_nonneg_nonneg; lia).
  assert (A8 : 3 * (X ^ 2 * a) <= X ^ 3).
  { rewrite E3. replace (3 * (X ^ 2 * a)) with (X ^ 2 * (3 * a)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (A9 : cA * X ^ 2 <= X ^ 3).
  { rewrite E3. rewrite (Z.mul_comm cA). apply Z.mul_le_mono_nonneg_l; lia. }
  assert (A10 : 0 <= X * Fi) by (apply Z.mul_nonneg_nonneg; lia).
  assert (A11 : cA * (X * Fi) <= X ^ 2).
  { rewrite E2. replace (cA * (X * Fi)) with (X * (cA * Fi)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (A12 : X <= X ^ 2).
  { rewrite E2. rewrite <- (Z.mul_1_r X) at 1. apply Z.mul_le_mono_nonneg_l; lia. }
  repeat split; (clear - A1 A10 A11 A12 A2 A3 A4 A5 A6 A7 A8 A9 FX HA HF X1 X2 X3;lia).
Qed.
Definition qq (a : Z) : Z := 184 * a + 59.
Ltac polyfin cA X Fi a Hc HF HX Ha HA :=
  destruct (mono cA X Fi a Hc HF HX Ha HA) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13 & M14 & M15 & M16 & M17 & M18);
  unfold qq; lia.
Section Odd.
Variables X Fi a : Z.
Hypothesis HF : 1 <= Fi.
Hypothesis HX : 16 * Fi <= X.
Hypothesis Ha : 0 <= a.
Hypothesis HA : 3 * a + 1 <= X.
Let Hc : 1 <= 16 := ltac:(lia).
Lemma P4_o : P 65536 X * P 65536 X * P 65536 X * P 65536 X = 18446744073709551616 * X ^ 4.
Proof. unfold P. ring. Qed.
Lemma b3_o : b3 65536 X a = 8796093022208 * X ^ 2 - 828 * a - 248.
Proof. cbv [b3 p P]. ring. Qed.
Lemma o_G1 : 25 * b3 65536 X a + 900 * qq a <= g75 65536 X Fi a.
Proof using HF HX Ha HA. rewrite b3_o, g75_o. polyfin 16 X Fi a Hc HF HX Ha HA. Qed.
Lemma o_G3 : 600 * qq a <= I75 65536 X Fi a true.
Proof using HF HX Ha HA. rewrite I75_o. polyfin 16 X Fi a Hc HF HX Ha HA. Qed.
Lemma o_G4 : I75 65536 X Fi a true + 675 <= 75 * 16777216 * (P 65536 X * P 65536 X * P 65536 X * P 65536 X).
Proof using HF HX Ha HA. rewrite I75_o, P4_o. polyfin 16 X Fi a Hc HF HX Ha HA. Qed.
Lemma o_G5 : 320 * (32 * qq a + 28) + 256 <= H0 65536 X Fi a.
Proof using HF HX Ha HA. rewrite H0_o. polyfin 16 X Fi a Hc HF HX Ha HA. Qed.
Lemma o_G6 : 75 * H0 65536 X Fi a <= 1280 * I75 65536 X Fi a true + 672000.
Proof using HF HX Ha HA. rewrite H0_o, I75_o. polyfin 16 X Fi a Hc HF HX Ha HA. Qed.
Lemma o_mod : g75 65536 X Fi a mod 4 = 3 /\ b3 65536 X a mod 4 = 0.
Proof.
  split.
  - rewrite g75_o. match goal with |- ?e mod 4 = 3 => replace e with (3 + ((527112760427198643898941440) * (X ^ 4) + (-3490585147347689904537600) * (X ^ 3 * Fi) + (-346335607437813350400) * (X ^ 3) + (-332888140425461760) * (X ^ 2 * Fi) + (-21110623253299200) * (X ^ 2 * a) + (-6815282039357440) * (X ^ 2) + (-6746170982400) * (X * Fi) + (-79530600) * (X) + (-643365) * (Fi) + (-9975) * (a) + (-3232)) * 4) by ring end.
    rewrite Z_mod_plus_full. reflexivity.
  - rewrite b3_o. match goal with |- ?e mod 4 = 0 => replace e with (0 + ((2199023255552) * X ^ 2 + (-207) * a + (-62)) * 4) by ring end.
    rewrite Z_mod_plus_full. reflexivity.
Qed.
Lemma o_ratio : let D := 16777216 * (P 65536 X * P 65536 X * P 65536 X * P 65536 X) in
  65 * (75 * D) <= 100 * I75 65536 X Fi a true /\ 100 * I75 65536 X Fi a true <= 67 * (75 * D) /\
  122 * (320 * D) <= 1000 * (H0 65536 X Fi a - 256) /\ 1000 * H0 65536 X Fi a <= 123 * (320 * D) /\
  20 * 75 * H0 65536 X Fi a <= 1280 * I75 65536 X Fi a true.
Proof using HF HX Ha HA. cbv zeta. rewrite H0_o, I75_o, P4_o. polyfin 16 X Fi a Hc HF HX Ha HA. Qed.
End Odd.
Section Even.
Variables X Fi a : Z.
Hypothesis HF : 1 <= Fi.
Hypothesis HX : 64 * Fi <= X.
Hypothesis Ha : 0 <= a.
Hypothesis HA : 3 * a + 1 <= X.
Let Hc : 1 <= 64 := ltac:(lia).
Lemma P4_e : P 16384 X * P 16384 X * P 16384 X * P 16384 X = 72057594037927936 * X ^ 4.
Proof. unfold P. ring. Qed.
Lemma b3_e : b3 16384 X a = 549755813888 * X ^ 2 - 828 * a - 248.
Proof. cbv [b3 p P]. ring. Qed.
Lemma e_G1 : 25 * b3 16384 X a + 900 * qq a <= g75 16384 X Fi a.
Proof using HF HX Ha HA. rewrite b3_e, g75_e. polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
Lemma e_G3 : 600 * qq a <= I75 16384 X Fi a false.
Proof using HF HX Ha HA. rewrite I75_e. polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
Lemma e_G4 : I75 16384 X Fi a false + 675 <= 75 * 16777216 * (P 16384 X * P 16384 X * P 16384 X * P 16384 X).
Proof using HF HX Ha HA. rewrite I75_e, P4_e. polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
Lemma e_G5 : 320 * (32 * qq a + 28) + 256 <= H0 16384 X Fi a.
Proof using HF HX Ha HA. rewrite H0_e. polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
Lemma e_G6 : 1280 * I75 16384 X Fi a false + 24000 * (3 * qq a + 35) + 19200 <= 75 * H0 16384 X Fi a.
Proof using HF HX Ha HA. rewrite H0_e, I75_e. polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
Lemma e_mod : g75 16384 X Fi a mod 4 = 3 /\ b3 16384 X a mod 4 = 0.
Proof.
  split.
  - rewrite g75_e. match goal with |- ?e mod 4 = 3 => replace e with (3 + ((2002613124287047128842240) * (X ^ 4) + (-54540392927307654758400) * (X ^ 3 * Fi) + (-5433016806329548800) * (X ^ 3) + (-20805508776591360) * (X ^ 2 * Fi) + (-1319413953331200) * (X ^ 2 * a) + (-427699826851840) * (X ^ 2) + (-1686542745600) * (X * Fi) + (-20548200) * (X) + (-643365) * (Fi) + (-9975) * (a) + (-3232)) * 4) by ring end.
    rewrite Z_mod_plus_full. reflexivity.
  - rewrite b3_e. match goal with |- ?e mod 4 = 0 => replace e with (0 + ((137438953472) * X ^ 2 + (-207) * a + (-62)) * 4) by ring end.
    rewrite Z_mod_plus_full. reflexivity.
Qed.
Lemma e_ratio : let D := 16777216 * (P 16384 X * P 16384 X * P 16384 X * P 16384 X) in
  37 * (75 * D) <= 2000 * I75 16384 X Fi a false /\ 1000 * I75 16384 X Fi a false <= 29 * (75 * D) /\
  114 * (320 * D) <= 1000 * (H0 16384 X Fi a - 256) /\ 1000 * H0 16384 X Fi a <= 116 * (320 * D) /\
  2 * (24000 * D) <= 10000 * (75 * (H0 16384 X Fi a - 256) - 1280 * I75 16384 X Fi a false).
Proof using HF HX Ha HA. cbv zeta. rewrite H0_e, I75_e, P4_e. polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
End Even.
