(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e21_to_e196_balance.
From L3 Require lin3b1_jump lin3e35_kap lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e83_law.
Import lin3e35_kap lin3b1_jump lin3e36_res lin3e89_arr.
Definition p2 (n : Z) : Z := Z.shiftl 1 n.
Lemma p2_pow n : p2 n = 2 ^ n.   Proof. apply Z.shiftl_1_l. Qed.
Definition uK (ka : nat) : Z := 4 ^ Z.of_nat ka.
Definition cqK (ka : nat) : Z := 87 + 30 * uK ka.
Definition pK (ka : nat) : Z := Z.of_nat (P0K ka).
(* The first amount is the combined charge, in fifteenths. The
   register correction cancels before either coordinate is rounded. *)
Definition price_at ka i :=
  29 * Z.of_N (GK ka i) + 2 * dZK ka - 3 * pZ ka - 11.
Definition room_at ka i :=
  2 * Z.of_N (GK ka i) + 6 * pZ ka + 30 + 8 * Z.of_N (LpN (P0K ka)).
Definition fee15 ka i :=
  22 * (fZ ka * fZ ka) - 30 * (fZ ka * price_at ka i) + 90 * pZ ka + 98.
Definition tok15 ka i :=
  fee15 ka i + 10 * fZ ka + 285 * Z.of_N (GK ka i) + 15 * dZK ka + 90 * pZ ka + 515.
Definition tok1 (ka i : nat) := tok15 ka i / 15.
Definition Bq (ka : nat) : Z := let p := pK ka in 15 * p2 (3 * p + 7) + 3 * p2 (2 * p + 5) - p2 (p + 2).
Definition Yq (ka i j : nat) : Z := 1479 * cqK ka * 1021 ^ Z.of_nat (j - 2) * p2 (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)).
Definition tokJ (ka i j : nat) : Z :=
  let p := pK ka in p2 (4 * p + 9) + 3 * p2 (p + 3) - Yq ka i j * Bq ka + (320 * uK ka + 103 + Yq ka i j) / 5.
Lemma token_form k i j : let a := 2 ^ pK k in let y := Yq k i j in
  tokJ k i j = 512 * (a*a*a*a) + 24*a - y * (1920 * (a*a*a) + 96 * (a*a) - 4*a) + (320*uK k + 103 + y)/5.
Proof.
  intros a y. unfold tokJ, Bq. cbv zeta. rewrite !p2_pow.
  assert (P : 0 <= pK k) by (unfold pK; lia).
  rewrite !Z.pow_add_r by lia. rewrite (Z.mul_comm 4 (pK k)), (Z.mul_comm 3 (pK k)), (Z.mul_comm 2 (pK k)).
  rewrite !Z.pow_mul_r by lia. fold a y. ring.
Qed.
Lemma Yq2 k i : (2 <= i)%nat -> 64 * Yq k i 2 = 1479 * cqK k * 16 ^ Z.of_nat i.
Proof.
  intro H. unfold Yq. rewrite p2_pow. change (Z.of_nat (2 - 2)) with 0.
  rewrite Z.pow_0_r, Z.mul_0_r, Z.sub_0_r. change 16 with (2 ^ 4).
  rewrite <- Z.pow_mul_r by lia. replace (4 * Z.of_nat i) with (6 + (4 * Z.of_nat i - 6)) at 2 by lia.
  rewrite Z.pow_add_r by lia. ring.
Qed.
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
(* The price is 12 modulo 60. Its divisibility by 12 and its
   residue 2 modulo 5 both remain valid at the smallest exponent. *)
Lemma Yq_shape ka i j : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  exists z, Yq ka i j = 12 + 60*z /\ 0 <= z.
Proof.
  intro H. set (m:=Z.of_nat i - 2 - 2 * Z.of_nat (j-2)).
  assert (M:0<=m) by (unfold m;lia).
  assert (P:0<Yq ka i j).
  { unfold Yq,cqK,uK. rewrite p2_pow. repeat apply Z.mul_pos_pos; lia. }
  exists (Yq ka i j / 60). split; [|apply Z.div_pos;lia].
  unfold Yq,cqK. rewrite p2_pow.
  replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2+4*m) by (unfold m; lia).
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2^4) with 16. change (2^2) with 4.
  destruct (pow16 m M) as [a A], (pow1021 (Z.of_nat (j-2)) ltac:(lia)) as [b B].
  rewrite A,B. generalize (uK ka). intro u. lia.
Qed.
Lemma tokJ_linear ka i j : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  5 * tokJ ka i j = 5 * (p2 (4*pK ka+9) + 3*p2 (pK ka+3))
    + 320*uK ka + 103 - (5*Bq ka-1)*Yq ka i j.
Proof.
  intro H. destruct (Yq_shape ka i j H) as [z [E _]]. unfold tokJ. cbv zeta. rewrite E.
  replace (320*uK ka+103+(12+60*z)) with ((64*uK ka+23+12*z)*5) by ring.
  rewrite Z.div_mul by lia. ring.
Qed.
Lemma token_exact k i j : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  let a := 2 ^ pK k in let y := Yq k i j in
  5 * tokJ k i j = 2560 * (a*a*a*a) + 120*a - y * (9600 * (a*a*a) + 480 * (a*a) - 20*a - 1) + 320*uK k + 103.
Proof.
  intros H a y. unfold y. rewrite token_form. cbv zeta. fold a.
  destruct (Yq_shape k i j H) as (z & -> & _).
  replace (320*uK k + 103 + (12 + 60*z)) with ((64*uK k + 23 + 12*z)*5) by ring.
  rewrite Z.div_mul by lia. ring.
Qed.
Theorem tokJ_m12 ka i j : (2 <= j)%nat -> 8 * Z.of_nat (j - 2) <= 4 * Z.of_nat i - 6 -> tokJ ka i j mod 12 = 11.
Proof.
  intros Hj He. pose proof (tokJ_linear ka i j ltac:(lia)) as L.
  destruct (Yq_shape ka i j ltac:(lia)) as [z [E _]], (pow4_3 (Z.of_nat ka) ltac:(lia)) as [v V].
  unfold uK in L. rewrite V,E,!p2_pow in L.
  assert (Hp : 0 <= pK ka) by (unfold pK;lia). set (p:=pK ka) in *.
  replace (4*p+9) with (1+4*(p+2)) in L by lia.
  rewrite !Z.pow_add_r, Z.pow_mul_r in L by lia. change (2^4) with 16 in L.
  destruct (pow16_12 (p+2) ltac:(lia)) as [w W]. rewrite W in L.
  change (2^1) with 2 in L. change (2^3) with 8 in L. lia.
Qed.
Lemma Yq_shift ka i j : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  Yq ka (i+2) j = 256*Yq ka i j.
Proof.
  intro H. unfold Yq. rewrite !p2_pow.
  replace (4*Z.of_nat (i+2)-6-8*Z.of_nat (j-2)) with (4*Z.of_nat i-6-8*Z.of_nat (j-2)+8) by lia.
  rewrite Z.pow_add_r by lia. change (2^8) with 256. ring.
Qed.
End lin3e105_model.
