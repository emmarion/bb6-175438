(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e26_to_e485_digits.
From L3 Require lin3e36_res.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e83_law.
Import lin3e35_kap.
Definition p2 (n : Z) : Z := Z.shiftl 1 n.
Lemma p2_pow n : p2 n = 2 ^ n.   Proof. apply Z.shiftl_1_l. Qed.
Definition uK (ka : nat) : Z := 4 ^ Z.of_nat ka.
Definition cqK (ka : nat) : Z := 87 + 30 * uK ka.
Definition pK (ka : nat) : Z := Z.of_nat (P0K ka).
Definition sArr45 (ka i : nat) : Z :=
  let p := pK ka in let u := uK ka in let c := cqK ka in let e := 4 * Z.of_nat i in
  11 * p2 (4 * p + 9) - 435 * c * p2 (3 * p + 9 + e) - 15 * p2 (3 * p + 7) - 87 * c * p2 (2 * p + 7 + e)
  - (10 * u - 1) * p2 (2 * p + 9) + 575 * u + 15 * Z.of_nat ka - 42.
Definition nArr15 (ka i : nat) : Z :=
  let p := pK ka in let u := uK ka in let c := cqK ka in let e := 4 * Z.of_nat i in
  5 * p2 (2 * p + 5) + 285 * c * p2 (p + 4 + e) - 15 * p2 (p + 4) + 57 * c * p2 (e + 2) - (1215 * u + 15 * Z.of_nat ka + 31).
Definition tgArr15 (ka i : nat) : Z :=
  let p := pK ka in let u := uK ka in let c := cqK ka in let e := 4 * Z.of_nat i in
  5 * p2 (2 * p + 5) + 15 * c * p2 (p + 5 + e) - 15 * p2 (p + 3) + 3 * c * p2 (e + 3) - (320 * u - 142).
Definition sArr (ka i : nat) : Z := sArr45 ka i / 45.
Definition nArr (ka i : nat) : Z := nArr15 ka i / 15.
Definition tgArr (ka i : nat) : Z := tgArr15 ka i / 15.
Definition tok1 (ka i : nat) : Z := 3 * sArr ka i + nArr ka i + 6.
Definition Bq (ka : nat) : Z := let p := pK ka in 15 * p2 (3 * p + 7) + 3 * p2 (2 * p + 5) - p2 (p + 2).
Definition Yq (ka i j : nat) : Z := 1479 * cqK ka * 1021 ^ Z.of_nat (j - 2) * p2 (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)).
Definition tokJ (ka i j : nat) : Z :=
  let p := pK ka in p2 (4 * p + 9) + 3 * p2 (p + 3) - Yq ka i j * Bq ka + (320 * uK ka + 103 + Yq ka i j) / 5.
Lemma Yq_step ka i j : (2 <= j)%nat -> 8 * Z.of_nat (S j - 2) <= 4 * Z.of_nat i - 6 -> 256 * Yq ka i (S j) = 1021 * Yq ka i j.
Proof.
  intros Hj He. unfold Yq. rewrite !p2_pow.
  replace (Z.of_nat (S j - 2)) with (Z.of_nat (j - 2) + 1) in * by lia.
  rewrite Z.pow_add_r by lia. change (1021 ^ 1) with 1021.
  replace (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) with ((4 * Z.of_nat i - 6 - 8 * (Z.of_nat (j - 2) + 1)) + 8) by lia.
  rewrite (Z.pow_add_r 2 _ 8) by lia. change (2 ^ 8) with 256. ring.
Qed.
End lin3e83_law.

Module lin3e89_tokj.
Import lin3e8_arith lin3e35_kap lin3e35_hcr lin3e36_res lin3e83_law.
Lemma pow1_5 x n : x mod 5 = 1 -> 0 <= n -> x ^ n mod 5 = 1.
Proof.
  intros Hx. revert n. apply natlike_ind; [reflexivity|]. intros n Hn IH.
  rewrite Z.pow_succ_r by exact Hn. rewrite Z.mul_mod, Hx, IH by lia. reflexivity.
Qed.
Lemma mod5_ex y r : y mod 5 = r -> exists z, y = 5 * z + r.
Proof. intro H. exists (y / 5). rewrite <- H. apply Z.div_mod. lia. Qed.
Definition Y0 (ka m : nat) (t : Z) : Z := 4 * (1479 * cqK ka * 1021 ^ Z.of_nat m * 16 ^ t).
Lemma Y0_mod ka m t : 0 <= t -> Y0 ka m t mod 5 = 2.
Proof.
  intro Ht. unfold Y0, cqK.
  assert (E1 : 1021 ^ Z.of_nat m mod 5 = 1) by (apply pow1_5; [reflexivity | lia]).
  assert (E2 : 16 ^ t mod 5 = 1) by (apply pow1_5; [reflexivity | exact Ht]).
  assert (E3 : (87 + 30 * uK ka) mod 5 = 2).
  { replace (87 + 30 * uK ka) with (2 + (17 + 6 * uK ka) * 5) by ring. rewrite Z.mod_add by lia. reflexivity. }
  rewrite Z.mul_mod by lia. rewrite (Z.mul_mod _ (16 ^ t)) by lia. rewrite E2.
  rewrite (Z.mul_mod _ (1021 ^ Z.of_nat m)) by lia. rewrite E1.
  rewrite (Z.mul_mod 1479) by lia. rewrite E3. reflexivity.
Qed.
Lemma Yq_Y0 ka i j t : (2 <= j)%nat -> 0 <= t -> 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) = 4 * t + 2 ->
  Yq ka i j = Y0 ka (j - 2) t.
Proof.
  intros Hj Ht E. unfold Yq, Y0. rewrite E, p2_pow, Z.pow_add_r by lia.
  replace (2 ^ (4 * t)) with (16 ^ t) by (change 16 with (2 ^ 4); rewrite <- Z.pow_mul_r by lia; reflexivity).
  change (2 ^ 2) with 4. ring.
Qed.
Lemma Y0_t ka m t : 0 <= t -> Y0 ka m (t + 2) = 256 * Y0 ka m t.
Proof. intro Ht. unfold Y0. rewrite Z.pow_add_r by lia. change (16 ^ 2) with 256. ring. Qed.
Lemma Y0_m ka m t : 0 <= t -> Y0 ka (S m) t = 1021 * Y0 ka m t.
Proof. intro Ht. unfold Y0. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
Lemma tok_lin C B d z :
  C - 1021 * (5 * z + 2) * B + (5 * d + 3 + 1021 * (5 * z + 2)) / 5 =
  4 * (C - 256 * (5 * z + 2) * B + (5 * d + 3 + 256 * (5 * z + 2)) / 5) - 3 * (C - (5 * z + 2) * B + (5 * d + 3 + (5 * z + 2)) / 5).
Proof.
  replace (5 * d + 3 + 1021 * (5 * z + 2)) with ((d + 1021 * z + 409) * 5) by ring.
  replace (5 * d + 3 + 256 * (5 * z + 2)) with ((d + 256 * z + 103) * 5) by ring.
  replace (5 * d + 3 + (5 * z + 2)) with ((d + z + 1) * 5) by ring.
  rewrite !Z.div_mul by lia. ring.
Qed.
Theorem tokJ_step ka i j : (2 <= j)%nat -> (2 * j <= i)%nat ->
  tokJ ka i (S j) = 4 * tokJ ka i j - 3 * tokJ ka (i - 2) j.
Proof.
  intros Hj Hi. set (t := Z.of_nat i - 2 * Z.of_nat j).
  assert (Ht : 0 <= t) by (unfold t; lia).
  assert (E1 : Yq ka (i - 2) j = Y0 ka (j - 2) t) by (apply Yq_Y0; unfold t; lia).
  assert (E2 : Yq ka i j = 256 * Y0 ka (j - 2) t) by (rewrite <- Y0_t by exact Ht; apply Yq_Y0; unfold t; lia).
  assert (E3 : Yq ka i (S j) = 1021 * Y0 ka (j - 2) t).
  { rewrite <- Y0_m by exact Ht. replace (S (j - 2)) with (S j - 2)%nat by (clear - Hj;lia). apply Yq_Y0; unfold t; lia. }
  unfold tokJ. cbv zeta. rewrite E1, E2, E3.
  destruct (mod5_ex _ _ (Y0_mod ka (j - 2) t Ht)) as [z Ez]. rewrite Ez.
  replace (320 * uK ka + 103) with (5 * (64 * uK ka + 20) + 3) by ring.
  apply tok_lin.
Qed.
Theorem trail_law ka i K : forall m j r, (2 <= j)%nat -> (2 * (j + m) <= i + 2)%nat ->
  K + 6 - 3 * r = tokJ ka i j ->
  map (fun r => K + 6 - 3 * r) (trR K r (map (fun k => tokJ ka (i - 2) k - 6) (seq j m))) = map (tokJ ka i) (seq j (S m)).
Proof.
  induction m as [|m IH]; intros j r Hj Hi Hr.
  - cbn [seq map trR]. rewrite Hr. reflexivity.
  - cbn [seq map trR]. rewrite Hr. f_equal.
    apply (IH (S j)); [lia | lia |].
    rewrite (tokJ_step ka i j Hj ltac:(lia)), <- Hr. ring.
Qed.
Definition KRv (ka : nat) : Z := p2 (4 * pK ka + 9) - 18 * pK ka - 30.
Theorem tok2_alg ka i' : (1 <= ka)%nat ->
  15 * tokJ ka (S (S i')) 2 =
  15 * (KRv ka + 6) - 3 * (sArr45 ka i' + nArr15 ka i' + 90) + 3 * tgArr15 ka (S (S i'))
  + 3 * (sArr45 ka (S (S i')) + 15 * pK ka - 15 * Z.of_nat ka - 135).
Proof.
  intro Hk. unfold tokJ, Yq, Bq, sArr45, nArr15, tgArr15, KRv, cqK. cbv zeta.
  set (e := 4 * Z.of_nat i').
  assert (Ee : 4 * Z.of_nat (S (S i')) = e + 8) by (unfold e; lia). rewrite Ee.
  change (Z.of_nat (2 - 2)) with 0. change (1021 ^ 0) with 1.
  assert (EA : 2 ^ e = 5 * Z.of_N (Ai i') + 1).
  { pose proof (Ai_5 i') as H5. unfold e. replace (2 ^ (4 * Z.of_nat i')) with (Z.of_N (16 ^ N.of_nat i')); [lia|].
    rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 16) with (2 ^ 4). rewrite <- Z.pow_mul_r by lia. reflexivity. }
  assert (He : 0 <= e) by (unfold e; lia).
  set (p := pK ka). assert (Hp : 0 <= p) by (unfold p, pK; lia).
  set (u := uK ka). rewrite !p2_pow.
  assert (PW : forall x a b c, 0 <= a -> 0 <= b -> 0 <= c -> x = a * p + b * e + c -> 2 ^ x = (2 ^ p) ^ a * (2 ^ e) ^ b * 2 ^ c).
  { intros x a b c Ha Hb Hc ->. rewrite <- !Z.pow_mul_r, <- !Z.pow_add_r by lia. f_equal. ring. }
  rewrite (PW (4 * p + 9) 4 0 9), (PW (p + 3) 1 0 3), (PW (e + 8 - 6 - 8 * 0) 0 1 2), (PW (3 * p + 7) 3 0 7), (PW (2 * p + 5) 2 0 5),
    (PW (p + 2) 1 0 2), (PW (3 * p + 9 + e) 3 1 9), (PW (2 * p + 7 + e) 2 1 7), (PW (2 * p + 9) 2 0 9), (PW (p + 4 + e) 1 1 4),
    (PW (p + 4) 1 0 4), (PW (e + 2) 0 1 2), (PW (p + 5 + (e + 8)) 1 1 13), (PW (e + 8 + 3) 0 1 11), (PW (3 * p + 9 + (e + 8)) 3 1 17),
    (PW (2 * p + 7 + (e + 8)) 2 1 15) by (clear - e p;lia).
  rewrite EA. set (A := Z.of_N (Ai i')). set (w := 2 ^ p).
  rewrite !Z.pow_0_r, !Z.pow_1_r.
  match goal with |- context [?n / 5] =>
    replace n with ((64 * u + 35496 * u + 102959 + 5916 * (87 + 30 * u) * A) * 5) by ring end.
  rewrite Z.div_mul by lia.
  assert (EP : p = 23 * Z.of_N (lK ka) + 4) by (unfold p, pK, P0K; lia).
  assert (Eu : u = 3 * Z.of_N (lK ka) + 1) by (unfold u, uK; apply lK_Z; lia).
  rewrite EP, Eu. ring.
Qed.
Lemma Bq_pos ka : 1 <= Bq ka.
Proof.
  unfold Bq. cbv zeta. rewrite !p2_pow. set (p := pK ka). assert (Hp : 0 <= p) by (unfold p, pK; lia).
  assert (H1 : 2 ^ (p + 2) <= 2 ^ (2 * p + 5)) by (apply Z.pow_le_mono_r; lia).
  assert (H2 : 0 < 2 ^ (3 * p + 7)) by (apply Z.pow_pos_nonneg; lia).
  assert (H3 : 0 < 2 ^ (2 * p + 5)) by (apply Z.pow_pos_nonneg; lia). lia.
Qed.
Lemma Y0_pos ka m t : 0 <= t -> 0 < Y0 ka m t.
Proof.
  intro Ht. unfold Y0, cqK, uK.
  assert (H1 : 0 < 4 ^ Z.of_nat ka) by (apply Z.pow_pos_nonneg; lia).
  assert (H2 : 0 < 1021 ^ Z.of_nat m) by (apply Z.pow_pos_nonneg; lia).
  assert (H3 : 0 < 16 ^ t) by (apply Z.pow_pos_nonneg; lia).
  repeat apply Z.mul_pos_pos; lia.
Qed.
Lemma tok_dec C B d z : 1 <= B -> 0 < 5 * z + 2 ->
  C - 1021 * (5 * z + 2) * B + (5 * d + 3 + 1021 * (5 * z + 2)) / 5 < C - 256 * (5 * z + 2) * B + (5 * d + 3 + 256 * (5 * z + 2)) / 5.
Proof.
  intros HB Hz.
  replace (5 * d + 3 + 1021 * (5 * z + 2)) with ((d + 1021 * z + 409) * 5) by ring.
  replace (5 * d + 3 + 256 * (5 * z + 2)) with ((d + 256 * z + 103) * 5) by ring.
  rewrite !Z.div_mul by lia.
  assert (H : (5 * z + 2) * 1 <= (5 * z + 2) * B) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Theorem tokJ_dec ka i j : (2 <= j)%nat -> (2 * j <= i)%nat -> tokJ ka i (S j) < tokJ ka i j.
Proof.
  intros Hj Hi. set (t := Z.of_nat i - 2 * Z.of_nat j).
  assert (Ht : 0 <= t) by (unfold t; lia).
  assert (E2 : Yq ka i j = 256 * Y0 ka (j - 2) t) by (rewrite <- Y0_t by exact Ht; apply Yq_Y0; unfold t; lia).
  assert (E3 : Yq ka i (S j) = 1021 * Y0 ka (j - 2) t).
  { rewrite <- Y0_m by exact Ht. replace (S (j - 2)) with (S j - 2)%nat by lia. apply Yq_Y0; unfold t; lia. }
  unfold tokJ. cbv zeta. rewrite E2, E3. pose proof (Y0_pos ka (j - 2) t Ht) as HY.
  destruct (mod5_ex _ _ (Y0_mod ka (j - 2) t Ht)) as [z Ez]. rewrite Ez in *.
  replace (320 * uK ka + 103) with (5 * (64 * uK ka + 20) + 3) by ring.
  apply tok_dec; [apply Bq_pos | exact HY].
Qed.
Theorem tokJ_anti ka i j j' : (2 <= j)%nat -> (j <= j')%nat -> (2 * j' <= i + 2)%nat -> tokJ ka i j' <= tokJ ka i j.
Proof.
  intros Hj Hjj. induction Hjj as [|j' Hjj IH]; intro Hi; [lia|].
  pose proof (tokJ_dec ka i j' ltac:(lia) ltac:(lia)). specialize (IH ltac:(lia)). lia.
Qed.
End lin3e89_tokj.
