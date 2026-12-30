From L3 Require lin3e109_poly.
From L3 Require Import e21_to_e196_balance e72_climb_to_climb.
From Coq Require Import Arith NArith ZArith Lia Znumtheory Zpow_facts Setoid.
#[local] Existing Instances eqm_setoid Zmult_eqm Zminus_eqm Zplus_eqm.
Import lin3e78_old lin3e72_word.
Module QP := lin3e109_poly.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Import QP.
(* Discard the multiples of Fi before evaluating the low digits. *)
Lemma T225_low M Fi a : M <> 0 -> (M | Fi) -> (M | T225 ((3 * a + 1) * Fi) Fi a + 169200 * a + 60840).
Proof.
  intros NZ H. assert (E : eqm M Fi 0) by (unfold eqm; rewrite Z.mod_0_l by lia; apply Z.mod_divide; assumption).
  apply Z.mod_divide; [exact NZ|]. rewrite <- (Z.mod_0_l M NZ).
  fold (eqm M (T225 ((3 * a + 1) * Fi) Fi a + 169200 * a + 60840) 0).
  cbv [T225 De Fe QP.I75 QP.V15 QP.g75 QP.T5 QP.K5 QP.G5 QP.b3 QP.Iw15 QP.Y15 QP.f QP.d QP.pZ QP.p QP.A QP.P].
  setoid_rewrite E. unfold eqm. f_equal. ring.
Qed.
Lemma short_gap m j d : (2 <= m)%nat -> (1 <= j < m + 6)%nat ->
  0 < d -> 15 * d <= 48 * Z.of_nat j + 24 ->
  ~ (4 ^ Z.of_nat (Nat.min (S j) (m + 3)) | 296 - 15 * d).
Proof.
  intros M J D U H. set (n := Nat.min (S j) (m + 3)) in *.
  assert (A : (2 <= n /\ j <= n + 2 /\ (n < 5 -> S j = n))%nat) by (unfold n; lia).
  destruct (Nat.lt_ge_cases n 5) as [L|L].
  - destruct H as [c E]. destruct n as [|[|[|[|[|n]]]]]; lia.
  - assert (B : 48 * Z.of_nat n + 120 < 4 ^ Z.of_nat n).
    { clear - L. induction L as [|n L IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
    apply Z.divide_abs_r in H. apply Z.divide_pos_le in H; lia.
Qed.
(* A bad suffix would put T within d of a multiple of 4^(j+1).
   For short suffixes the term 3760w vanishes. For long suffixes the
   residue lies strictly between zero and the modulus. *)
Lemma landing_clear m q a T : (2 <= m)%nat -> 3 * a + 1 = 4 ^ Z.of_nat (S m) ->
  Z.of_nat q = 184 * a + 59 -> 0 <= T ->
  (4 ^ Z.of_nat (m + 7) | 225 * T + 169200 * a + 60840) ->
  T mod 4 = 0 /\ clearWord (Z.to_N T) q.
Proof.
  intros Hm A Q Pos Low. set (w := 4 ^ Z.of_nat (S m)) in *.
  assert (S7 : 4 ^ Z.of_nat (m + 7) = 4096 * w).
  { unfold w. replace (Z.of_nat (m + 7)) with (6 + Z.of_nat (S m)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (G : (4 ^ Z.of_nat (m + 7) | 15 * T + 3760 * w + 296)).
  { apply (Gauss _ 15).
    - replace (15 * (15 * T + 3760 * w + 296)) with (225 * T + 169200 * a + 60840) by lia. exact Low.
    - apply rel_prime_sym, rel_prime_Zpower_r; [lia|]. apply Zgcd_1_rel_prime. reflexivity. }
  split.
  - destruct G as [c E]. rewrite S7 in E. lia.
  - intros j d J (D & U) H. apply N.Lcm0.mod_divide in H as [c E].
    apply (f_equal Z.of_N) in E. rewrite N2Z.inj_add, N2Z.inj_mul, p4_NZ, Z2N.id in E by lia.
    assert (Gap : (4 ^ Z.of_nat (S j) | T + Z.of_N d)) by (exists (Z.of_N c); lia).
    destruct (Nat.lt_ge_cases j (m + 6)) as [L|L].
    + set (n := Nat.min (S j) (m + 3)).
      assert (W : (4 ^ Z.of_nat n | 16 * w)).
      { replace (16 * w) with (4 ^ Z.of_nat (m + 3)).
        - apply p4_dvd. unfold n. lia.
        - unfold w. replace (Z.of_nat (m + 3)) with (2 + Z.of_nat (S m)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
      destruct (Z.divide_trans _ _ _ (p4_dvd n (S j) ltac:(unfold n; lia)) Gap) as [u X].
      destruct (Z.divide_trans _ _ _ (p4_dvd n (m+7) ltac:(unfold n; lia)) G) as [v Y].
      destruct W as [f F]. apply (short_gap m j (Z.of_N d) Hm ltac:(lia) ltac:(lia) ltac:(lia)).
      exists (v - 15*u - 235*f). fold n. lia.
    + destruct (Z.divide_trans _ _ _ (p4_dvd (m+7) (S j) ltac:(lia)) Gap) as [u X].
      assert (R : (4 ^ Z.of_nat (m + 7) | 3760 * w + 296 - 15 * Z.of_N d)).
      { destruct G as [v Y]. exists (v - 15*u). lia. }
      apply Z.divide_pos_le in R; lia.
Qed.
