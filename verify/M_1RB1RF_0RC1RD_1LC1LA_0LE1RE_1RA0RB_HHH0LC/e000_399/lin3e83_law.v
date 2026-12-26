From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
