(* The token that a visit gives to its child, as a formula in the index of the pair and the index of the visit. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent list_read price_register register_jump row_price_bounds size_costs size_level.
Import child_behind_parent size_level size_costs register_jump list_read price_register register_size.
Export size_level(pK, cqK, uK_l, pK_l).
Local Open Scope Z_scope.
(* The value of the child that the pair i starts, and what the row in front of it and its parent take. *)
Definition price_at ka i :=
  29 * GK ka i + 2 * dK ka - 3 * pK ka - 11.
Definition room_at ka i :=
  2 * GK ka i + 12 * pK ka + 46 + 8 * Z.of_N (LpN (P0K ka)).
(* What this child costs, and its token: the first token of the pair. *)
Definition pairFee ka i := childPrice (P0K ka) (price_at ka i).
Definition tok1 (ka i : nat) := childToken (P0K ka) (3 * (16 * GK ka i + dK ka) + 9 * pK ka + 31) (price_at ka i).
Lemma tok1_15 ka i : let F := FF (P0K ka) in
  15 * tok1 ka i = 22 * F * F - 30 * F * price_at ka i + 10 * F + 285 * GK ka i + 15 * dK ka + 180 * pK ka + 613.
Proof.
  cbv zeta. unfold tok1, childToken. pose proof (child_price (P0K ka) (price_at ka i)) as E. pose proof (FF_LpN (P0K ka)).
  set (f := childPrice _ _) in *. clearbody f. unfold price_at at 1. lia.
Qed.
(* The mass of one unit of the price Yq. *)
Definition unitK (ka : nat) : Z := let a := 2 ^ pK ka in (20*a+1)*(480*a*a-1).
Definition Yq (ka i j : nat) : Z := 1479 * cqK ka * 1021 ^ Z.of_nat (j - 2) * 2 ^ (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)).
(* THE PRICE OF A PAIR. The pair i pays its first child from the first token of the pair before it. At every older contact it has
   taken the step reG of a row of growth 256. *)
Definition firstK ka i := tok1 ka (i-2) - 2 - room_at ka i - pairFee ka i.
Definition remT ka i j := Nat.iter (j-2) (row_price_bounds.reG 256 (size_costs.crK ka)) (firstK ka (i-2*(j-2))).
Definition tokJ ka i j := KR (PK ka) + 6 - 3*remT ka i j.
Lemma remT_re ka i j : (2 <= j)%nat -> row_price_bounds.reG 256 (size_costs.crK ka) (remT ka i j) = remT ka (i+2) (S j).
Proof. intro J. unfold remT. replace (S j-2)%nat with (S (j-2)) by lia. rewrite Nat.iter_succ. do 3 f_equal. lia. Qed.
Lemma Yq2 k i : (2 <= i)%nat -> 64 * Yq k i 2 = 1479 * cqK k * 16 ^ Z.of_nat i.
Proof.
  intro H. unfold Yq. change (Z.of_nat (2 - 2)) with 0.
  rewrite Z.pow_0_r, Z.mul_0_r, Z.sub_0_r. change 16 with (2 ^ 4).
  rewrite <- Z.pow_mul_r by lia. replace (4 * Z.of_nat i) with (6 + (4 * Z.of_nat i - 6)) at 2 by lia.
  rewrite Z.pow_add_r by lia. ring.
Qed.
Lemma Yq_four ka i j : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) -> exists z, Yq ka i j = 5916*z /\ 0 < z.
Proof.
  intro H. exists (cqK ka * 1021 ^ Z.of_nat (j-2) * 2 ^ (4*Z.of_nat i-8-8*Z.of_nat (j-2))). unfold Yq,cqK. rewrite ?p4_eq. split; [|repeat apply Z.mul_pos_pos; lia].
  replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (4*Z.of_nat i-8-8*Z.of_nat (j-2)+2) by lia. rewrite Z.pow_add_r by lia. change (2^2) with 4. ring.
Qed.
Lemma Yq_low ka i j : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) -> 12 <= Yq ka i j.
Proof. intro H. destruct (Yq_four ka i j H) as (z & E & Z). lia. Qed.
Lemma Yq_shift ka i j : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  Yq ka (i+2) j = 256*Yq ka i j.
Proof.
  intro H. unfold Yq.
  replace (4*Z.of_nat (i+2)-6-8*Z.of_nat (j-2)) with (4*Z.of_nat i-6-8*Z.of_nat (j-2)+8) by lia.
  rewrite Z.pow_add_r by lia. change (2^8) with 256. ring.
Qed.
Lemma Yq_next ka i j : (2 <= j)%nat -> Yq ka (i+2) (S j) = 1021*Yq ka i j.
Proof.
  intro J. unfold Yq. replace (4*Z.of_nat (i+2)-6-8*Z.of_nat (S j-2)) with (4*Z.of_nat i-6-8*Z.of_nat (j-2)) by lia.
  replace (Z.of_nat (S j-2)) with (Z.succ (Z.of_nat (j-2))) by lia. rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma Yq_step ka i j : (2 <= j)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (S j - 2) -> 256 * Yq ka i (S j) = 1021 * Yq ka i j.
Proof. intros J H. rewrite <- (Yq_shift ka i (S j) H). exact (Yq_next ka i j J). Qed.
