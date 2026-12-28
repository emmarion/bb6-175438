(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e35_kap lin3e93_sweep.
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

Module lin3e482_price.
Import lin3e83_law lin3e93_sweep.
Lemma factor2 w t : 2*Z.of_nat w<=t ->
 exists z,p2 t=p4 w*z.
Proof.
 intro H. exists (2^(t-2*Z.of_nat w)).
 rewrite p2_pow,p4_eq. change 4 with (2^2).
 rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia.
Qed.
End lin3e482_price.

Module lin3e332_fast.
Import lin3e83_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition shift x n := if n <? 0 then 0 else Z.shiftl x n.
Lemma shift_ok x n : shift x n=x*p2 n.
Proof.
 unfold shift. rewrite p2_pow. destruct (n <? 0) eqn:H.
 - apply Z.ltb_lt in H. rewrite Z.pow_neg_r by lia. ring.
 - apply Z.ltb_ge in H. now rewrite Z.shiftl_mul_pow2.
Qed.
Definition quick ka i j :=
 let p:=pK ka in
 let u:=Z.of_nat (j-2) in
 let y:=shift (1479*cqK ka*1021^u) (4*Z.of_nat i-6-8*u) in
 p2 (4*p+9)+3*p2 (p+3) -
 (shift (15*y) (3*p+7)+shift (3*y) (2*p+5)-shift y (p+2)) +
 (320*uK ka+103+y)/5.
Lemma quick_eq ka i j : quick ka i j=tokJ ka i j.
Proof. unfold quick,tokJ,Yq,Bq. cbv zeta. rewrite !shift_ok. ring. Qed.
End lin3e332_fast.

Module lin3e105_model.
Import lin3e83_law.
Lemma pow16 k : 0 <= k -> exists s, 16 ^ k = 1 + 15 * s.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [s E]. exists (16 * s + 1).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow1021 k : 0 <= k -> exists z, 1021 ^ k = 1 + 60 * z.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [z E]. exists (1021 * z + 17).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow4_3 k : 0 <= k -> exists v, 4 ^ k = 1 + 3 * v.
Proof.
  revert k. apply natlike_ind; [exists 0; reflexivity|]. intros k Hk [v E]. exists (4 * v + 1).
  rewrite Z.pow_succ_r by exact Hk. lia.
Qed.
Lemma pow16_12 k : 1 <= k -> exists s, 16 ^ k = 4 + 12 * s.
Proof.
  intro H. destruct (pow16 (k - 1) ltac:(lia)) as [s E]. exists (1 + 20 * s).
  replace k with (Z.succ (k - 1)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Theorem tokJ_m12 ka i j : (2 <= j)%nat -> 8 * Z.of_nat (j - 2) <= 4 * Z.of_nat i - 6 -> tokJ ka i j mod 12 = 11.
Proof.
  intros Hj He. unfold tokJ, Yq, cqK, uK. rewrite !p2_pow.
  assert (Hp : 0 <= pK ka) by (unfold pK; lia). set (p := pK ka) in *.
  set (m := Z.of_nat i - 2 - 2 * Z.of_nat (j - 2)). assert (Hm : 0 <= m) by (unfold m; lia).
  replace (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) with (2 + 4 * m) by (unfold m; lia).
  replace (4 * p + 9) with (1 + 4 * (p + 2)) by lia.
  rewrite !Z.pow_add_r, !Z.pow_mul_r by lia. change (2 ^ 4) with 16. change (2 ^ 2) with 4. change (2 ^ 1) with 2. change (2 ^ 3) with 8.
  destruct (pow16 m Hm) as [s Es], (pow16_12 (p + 2) ltac:(lia)) as [s1 Es1], (pow1021 (Z.of_nat (j - 2)) ltac:(lia)) as [z Ez],
           (pow4_3 (Z.of_nat ka) ltac:(lia)) as [v Ev].
  rewrite Es, Es1, Ez, Ev. generalize (Bq ka). intro Bb. assert (H2 : 0 <= 2 ^ p) by (apply Z.pow_nonneg; lia). revert H2. generalize (2 ^ p). intros w Hw.
  replace (1479 * (87 + 30 * (1 + 3 * v)) * (1 + 60 * z) * (4 * (1 + 15 * s)))
    with (692172 + 60 * (8874 * v + 692172 * z + 173043 * s + 532440 * v * z + 133110 * v * s + 10382580 * z * s + 7986600 * v * z * s)) by ring.
  generalize (8874 * v + 692172 * z + 173043 * s + 532440 * v * z + 133110 * v * s + 10382580 * z * s + 7986600 * v * z * s). intro y.
  replace ((692172 + 60 * y) * Bb) with (12 * ((57681 + 5 * y) * Bb)) by ring. generalize ((57681 + 5 * y) * Bb). intro yb.
  lia.
Qed.
End lin3e105_model.
