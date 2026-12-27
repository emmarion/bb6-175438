From L3 Require lin3e109_poly.
From Coq Require Import ZArith Lia Ring Znumtheory Zpow_facts.
Module QP := lin3e109_poly.
Local Open Scope Z_scope.
Section S.
Variables X Fi a : Z.
Definition Pe := 16384 * X.
Definition ue := 4096 * X.
Definition Fke := 16 * Fi.
Definition Fe := 4096 * (Pe * Pe).
Definition pe := 46 * a + 12.
Definition De := 16777216 * (Pe * Pe * Pe * Pe).
Definition z15 := - 22272 * Fke - 120 * ue - 2310 * a - 678.
Definition Lm3 := 4 * ue - 1.
Definition EV1f := 4096 * (ue * ue) - 11403264 * (ue * Fke) - 122880 * (ue * a) - 39936 * ue - 76.
Definition EV2f := 65536 * (ue * ue) - 182452224 * (ue * Fke) - 1505280 * (ue * a) - 489216 * ue - 76.
Definition tA225 := 15 * (22 * Fe ^ 2 - 120 * ((2 * pe + 4) + 3) * (Fe + 1) - 127 - 30 * Fe * (80 * a + 28 - 8 * pe - 30) + 90)
  + 5 * (3 * (64 * z15 + 2080 * Lm3 + 15 * (8888 * a + 2714)) + 3 * (EV2f - 15 * (80 * a + 26)) + 15 * (2 * Fe + 60 * pe + 238)).
Definition Cl15 := EV1f + 16 * z15 + 520 * Lm3 + 15 * (1944 * a + 600) + 9 * QP.G5 16384 X Fi a 256 + 15 * (28 * pe + 112).
Definition Lam225 := tA225 + 225 * (53 + 178 * (4 * a + 1) - 1) - 15 * Cl15 - 3 * QP.g75 16384 X Fi a - 12 * QP.I75 16384 X Fi a false.
Definition T225 := Lam225 - 225 * De - 225 * (3 * (184 * a + 59) + 3).
End S.
Lemma T225_o X Fi a : T225 X Fi a + 169200 * a + 60840 =
  71669059490875428569088000 * X ^ 4 + 373546567492618420224000 * X ^ 3 * a +
  668228894145373386099916800 * X ^ 3 * Fi + 121819085019432773222400 * X ^ 3 +
  546237376679116800 * X ^ 2 * a + 1101225535506260951040 * X ^ 2 * Fi +
  177539072246415360 * X ^ 2 - 84934656000 * X * a -
  260391252787200 * X * Fi - 27976701600 * X - 291761460 * Fi.
Proof.
  cbv [T225 Lam225 Cl15 tA225 EV1f EV2f Lm3 z15 De pe Fe Fke ue Pe QP.I75 QP.H0 QP.V15 QP.g75 QP.T5 QP.K5 QP.G5 QP.b3 QP.Iw15 QP.Y15 QP.Yy QP.Bq QP.c0 QP.f QP.d QP.pZ QP.p QP.A QP.P].
  ring.
Qed.
Lemma De_o X : De X = 1208925819614629174706176 * X ^ 4.
Proof. cbv [De Pe]. ring. Qed.
Lemma T225_lin X Fi a tA Cl g I D q : 225 * tA = tA225 X Fi a -> 15 * Cl = Cl15 X Fi a -> 75 * g = QP.g75 16384 X Fi a ->
  75 * I = QP.I75 16384 X Fi a false -> D = De X -> q = 184 * a + 59 ->
  225 * (tA + 53 + 178 * (4 * a + 1) - (Cl + g + 4 * I) - 1 - D - 3 * q - 3) = T225 X Fi a.
Proof.
  intros E1 E2 E3 E4 E5 E6. unfold T225, Lam225. rewrite <- E1, <- E2, <- E3, <- E4, <- E5. lia.
Qed.
Section Rng.
Variables X Fi a : Z.
Hypothesis HF : 1 <= Fi.
Hypothesis HX : 64 * Fi <= X.
Hypothesis Ha : 0 <= a.
Hypothesis HA : 3 * a + 1 <= X.
Let Hc : 1 <= 64 := ltac:(lia).
Lemma T225_rng : 0 <= T225 X Fi a /\ T225 X Fi a < 225 * De X /\ 26 * (225 * De X) <= 100 * T225 X Fi a /\ 100 * T225 X Fi a <= 31 * (225 * De X).
Proof using HF HX Ha HA.
  pose proof (T225_o X Fi a) as E. rewrite De_o.
  destruct (QP.mono 64 X Fi a Hc HF HX Ha HA) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13 & M14 & M15 & M16 & M17 & M18).
  assert (N1 : 0 <= X * a) by (apply Z.mul_nonneg_nonneg; lia).
  assert (N2 : 3 * (X * a) <= X ^ 2).
  { replace (X ^ 2) with (X * X) by ring. replace (3 * (X * a)) with (X * (3 * a)) by ring. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (N3 : X ^ 3 <= X ^ 4).
  { replace (X ^ 4) with (X ^ 3 * X) by ring. rewrite <- (Z.mul_1_r (X ^ 3)) at 1. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (N4 : 64 * X ^ 3 <= X ^ 4).
  { replace (X ^ 4) with (X ^ 3 * X) by ring. rewrite (Z.mul_comm 64). apply Z.mul_le_mono_nonneg_l; (clear - HF HX M15 M4;lia). }
  repeat split; (clear - E HA HF HX Ha M1 M10 M12 M14 M15 M16 M3 M6 M8 N1 N2 N4;lia).
Qed.
End Rng.
Lemma dv_pow M X n : 0 < n -> (M | X) -> (M | X ^ n).
Proof.
  intros Hn [c E]. exists (c * X ^ (n - 1)). replace n with (1 + (n - 1)) at 1 by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r, E. ring.
Qed.
Ltac dvt := match goal with
  | |- (_ | _ + _) => apply Z.divide_add_r; dvt
  | |- (_ | _ - _) => apply Z.divide_sub_r; dvt
  | |- (_ | _ ^ _) => apply dv_pow; [lia|dvt]
  | |- (_ | _ * _) => first [apply Z.divide_mul_l; dvt | apply Z.divide_mul_r; dvt]
  | _ => assumption
  end.
Lemma T225_low M Fi a : (M | Fi) -> (M | T225 ((3 * a + 1) * Fi) Fi a + 169200 * a + 60840).
Proof.
  intro HFi. set (X := (3 * a + 1) * Fi).
  assert (HXd : (M | X)) by (unfold X; apply Z.divide_mul_r; exact HFi).
  rewrite T225_o. clearbody X. dvt.
Qed.
Lemma p4lt (n : nat) : (3 <= n)%nat -> 15 * Z.of_nat n + 1 < 4 ^ Z.of_nat n /\ 59 < 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [lia|]. intro H. destruct (Nat.eq_dec n 2) as [->|Hn]; [cbn; lia|].
  destruct (IH ltac:(lia)) as [A B]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma nodiv (n : nat) (x : Z) : 0 < Z.abs x < 4 ^ Z.of_nat n -> ~ (4 ^ Z.of_nat n | x).
Proof.
  intros H Hd. apply Z.divide_abs_r in Hd. apply Z.divide_pos_le in Hd; lia.
Qed.
Lemma pdiv (a b : nat) : (a <= b)%nat -> (4 ^ Z.of_nat a | 4 ^ Z.of_nat b).
Proof. intro H. exists (4 ^ Z.of_nat (b - a)). rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma small74 (n : nat) (r : Z) : (1 <= n)%nat -> 1 <= r <= Z.of_nat n + 5 -> (r <= Z.of_nat n \/ (3 <= n)%nat) -> ~ (4 ^ Z.of_nat n | 74 - 15 * r).
Proof.
  intros Hn Hr Hc. destruct (Nat.lt_ge_cases n 3) as [Hs|Hs].
  - destruct Hc as [Hc|Hc]; [|lia]. intros [c E].
    destruct n as [|[|[|n]]]; [lia| | |lia].
    + change (4 ^ Z.of_nat 1) with 4 in E. lia.
    + change (4 ^ Z.of_nat 2) with 16 in E. lia.
  - apply nodiv. destruct (p4lt n Hs) as [A B]. lia.
Qed.
Section Low.
Variables (m0 : nat) (a N : Z).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis Hw : 3 * a + 1 = 4 ^ Z.of_nat (S m0).
Hypothesis HN : (4 ^ Z.of_nat (m0 + 7) | 225 * (4 * N) + 169200 * a + 60840).
Let w := 4 ^ Z.of_nat (S m0).
Lemma M6 : 4 ^ Z.of_nat (m0 + 6) = 1024 * w.
Proof. unfold w. replace (Z.of_nat (m0 + 6)) with (5 + Z.of_nat (S m0)) by lia. rewrite Z.pow_add_r by lia. reflexivity. Qed.
Lemma w64 : 64 <= w.
Proof. unfold w. change 64 with (4 ^ 3). apply Z.pow_le_mono_r; lia. Qed.
Lemma N15 : (4 ^ Z.of_nat (m0 + 6) | 15 * N + 940 * w + 74).
Proof using Hm Hw HN.
  destruct HN as [c E].
  assert (E4 : 4 ^ Z.of_nat (m0 + 7) = 4 * 4 ^ Z.of_nat (m0 + 6)).
  { replace (Z.of_nat (m0 + 7)) with (Z.succ (Z.of_nat (m0 + 6))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  rewrite E4 in E. fold w in Hw.
  assert (E1 : 15 * (15 * N + 940 * w + 74) = c * 4 ^ Z.of_nat (m0 + 6)) by lia.
  assert (HD : (4 ^ Z.of_nat (m0 + 6) | 15 * (15 * N + 940 * w + 74))) by (exists c; exact E1).
  apply (Gauss _ 15); [exact HD|].
  apply rel_prime_sym, rel_prime_Zpower_r; [lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
Lemma high_ok r : 1 <= r <= 184 * a + 59 -> (N + r) mod 4 ^ Z.of_nat (m0 + 6) <> 0.
Proof using Hm Hw HN.
  intros Hr E. pose proof N15 as [c Ec]. pose proof M6 as E6. pose proof w64 as W. fold w in Hw.
  apply Z.mod_divide in E; [|lia]. destruct E as [d Ed].
  assert (HV : (4 ^ Z.of_nat (m0 + 6) | 940 * w + 74 - 15 * r)).
  { exists (c - 15 * d). lia. }
  apply Z.divide_pos_le in HV; lia.
Qed.
Lemma low_ok (j : nat) r : (j < m0 + 6)%nat -> 1 <= r <= Z.of_nat j + 1 -> (N + r) mod 4 ^ Z.of_nat (S j) <> 0.
Proof using Hm Hw HN.
  intros Hj Hr E. pose proof N15 as HN15. fold w in Hw.
  assert (P0 : 0 < 4 ^ Z.of_nat (S j)) by (apply Z.pow_pos_nonneg; lia).
  apply Z.mod_divide in E; [|lia].
  set (n := Nat.min (S j) (S m0)).
  assert (D1 : (4 ^ Z.of_nat n | N + r)) by (apply Z.divide_trans with (4 ^ Z.of_nat (S j)); [apply pdiv; unfold n; lia|exact E]).
  assert (D2 : (4 ^ Z.of_nat n | 15 * N + 940 * w + 74)) by (apply Z.divide_trans with (4 ^ Z.of_nat (m0 + 6)); [apply pdiv; unfold n; lia|exact HN15]).
  assert (D3 : (4 ^ Z.of_nat n | w)) by (unfold w; apply pdiv; unfold n; lia).
  destruct D1 as [c1 E1]. destruct D2 as [c2 E2]. destruct D3 as [c3 E3].
  apply (small74 n r); [unfold n; lia|unfold n; lia|unfold n; lia|].
  exists (c2 - 15 * c1 - 940 * c3). lia.
Qed.
End Low.
