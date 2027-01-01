(* A crossing is accepted when its token is at least capK, and the rest of the price then lands in its window. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require list_read mass_growth price_register register_jump row_price_bounds size_costs size_level token_formula.
Import child_behind_parent mass_growth row_price_bounds size_level size_costs price_register list_read token_formula register_jump register_size.
Local Open Scope Z_scope.
Lemma width ka : let a := 2 ^ pK ka in p4 (PK ka) = 16*(a*a*a*a).
Proof.
  intro a. unfold a. rewrite p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. change 16 with (2^4).
  unfold PK, pK. rewrite <- !Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma unit_low ka : 9000 * 2 ^ pK ka <= unitK ka.
Proof.
  unfold unitK. cbv zeta. pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)) as A. set (a := 2 ^ pK ka) in *.
  pose proof (Z.mul_le_mono_nonneg_l 1 a a ltac:(lia) ltac:(lia)). pose proof (Z.mul_le_mono_nonneg_r 1 (a*a) a ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma KR_form ka : (3 <= ka)%nat -> let a := 2 ^ pK ka in KR (PK ka) = 512*(a*a*a*a) - 18 * pK ka - 30.
Proof.
  intros K a. rewrite (size_costs.KR_R _ (size_costs.regP ka K)). pose proof (width ka) as W. cbv zeta in W. fold a in W.
  pose proof (register_size.L_A (PK ka)) as L. unfold PK, pK in *. lia.
Qed.
(* The first price pays the bill of its pair from the first token of the pair before the last. *)
Lemma tok2_alg ka i : remT ka (i + 2) 2 = tok1 ka i - 2 - room_at ka (i + 2) - pairFee ka (i + 2).
Proof. unfold remT, firstK. change (2-2)%nat with 0%nat. cbn [Nat.iter nat_rect Nat.mul]. rewrite Nat.sub_0_r, Nat.add_sub. reflexivity. Qed.
Lemma first_mass ka i : (3 <= ka)%nat -> vL 256 (crK ka) (remT ka (i+2) 2) = 17 * Yq ka (i+2) 2 * unitK ka.
Proof.
  intro K. unfold vL, crK. pose proof (tok2_alg ka i) as T. unfold pairFee in T.
  pose proof (tok1_15 ka i) as E. cbv zeta in E. pose proof (child_price (P0K ka) (price_at ka (i+2))) as E2. rewrite (FF_pK ka) in E, E2.
  set (t := tok1 ka i) in *. set (f := childPrice _ _) in *. clearbody f t.
  enough (X : 15 * remT ka (i+2) 2 + (120*2^pK ka + 1010*p4 ka - 107) = unitK ka * Yq ka (i+2) 2) by (clear - X; lia).
  rewrite T, !Z.mul_sub_distr_l, E, E2. clear T E E2 f t. unfold unitK. cbv zeta.
  assert (L : 3 * Z.of_N (LpN (P0K ka)) + 1 = 4 * (2 ^ pK ka * 2 ^ pK ka)) by (pose proof (LpN_Z (P0K ka)); rewrite <- A_square; lia).
  assert (Y : Yq ka (i+2) 2 = 4 * 1479 * cqK ka * 16 ^ Z.of_nat i).
  { pose proof (Yq2 ka (i+2) ltac:(lia)). rewrite Nat2Z.inj_add, Z.pow_add_r in H by lia. lia. }
  pose proof (GK_form ka K i) as G. rewrite Y. unfold room_at, price_at. rewrite Nat.add_comm. cbn [Nat.add GK]. unfold dK, cqK in *. rewrite (pK_l ka), (uK_l ka) in * by lia.
  clear - G L. lia.
Qed.
(* THE MASS of every price: the price is an iteration, so it is a power of 1021 times the mass of the first price. *)
Theorem price_mass ka : (3 <= ka)%nat -> forall i j, 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) -> vL 256 (crK ka) (remT ka i j) = 17 * Yq ka i j * unitK ka.
Proof.
  intros K i j E. pose proof (first_mass ka (i-2*(j-2)-2) K) as F. replace (i-2*(j-2)-2+2)%nat with (i-2*(j-2))%nat in F by lia.
  unfold remT in *. rewrite (iter_mass _ _ _ _ (vL_reG 256 (crK ka))). change (2-2)%nat with 0%nat in F. cbn [Nat.iter nat_rect] in F. rewrite Nat.mul_0_r, Nat.sub_0_r in F. rewrite F.
  unfold Yq. change (Z.of_nat (2-2)) with 0. change (muL 256) with 1021.
  replace (4 * Z.of_nat (i-2*(j-2)) - 6 - 8*0) with (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j-2)) by lia. ring.
Qed.
(* THE PRICE OF A PAIR, in its amount. The token and the charge are linear in the price, so this is the one relation between price and amount. *)
Theorem rem_exact ka : (3 <= ka)%nat -> forall i j, 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  15 * remT ka i j = unitK ka * Yq ka i j - (120*2^pK ka + 1010*p4 ka - 107).
Proof. intros K i j E. pose proof (price_mass ka K i j E) as M. unfold vL in M. unfold crK in M. lia. Qed.
Lemma remT_f ka : (3 <= ka)%nat -> forall i j, 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) -> 256 * remT ka i j + crK ka = remT ka (i + 2) j.
Proof. intros K i j E. pose proof (rem_exact ka K i j E). pose proof (rem_exact ka K (i+2) j ltac:(lia)) as F. rewrite (Yq_shift ka i j E) in F. unfold crK. lia. Qed.
Lemma pK_big ka : 92 * Z.of_nat ka - 65 <= pK ka.
Proof. rewrite pK_l. pose proof (lK_lin ka). lia. Qed.
Lemma rem_low ka i j : (3 <= ka)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) -> 9 * Z.of_nat (PK ka) + 109 <= remT ka i j.
Proof.
  intros K E. pose proof (rem_exact ka K i j E) as M. pose proof (Yq_low ka i j E) as Lo. pose proof (unit_low ka) as B. pose proof (pK_big ka) as L.
  assert (pK ka<2^pK ka) by (apply Z.pow_gt_lin_r;lia).
  assert (unitK ka*12 <= unitK ka*Yq ka i j) by (apply Z.mul_le_mono_nonneg_l;lia).
  pose proof (uK_l ka ltac:(lia)). pose proof (pK_l ka). unfold PK,pK in *. lia.
Qed.
(* THE PAIRS ARE THE MARKERS OF A ROW: the prices of index i are the old ones and those of index i+2 the new ones, and each step takes
   four times the new price less three times the old one. Both grow, so the tokens fall. *)
Lemma rem_next ka i j : (3 <= ka)%nat -> (2 <= j)%nat -> (2*j<=i+2)%nat ->
  remT ka i j < remT ka (i+2) j /\ remT ka (i+2) (S j) = 4*remT ka (i+2) j - 3*remT ka i j.
Proof.
  intros K J I. pose proof (remT_f ka K i j ltac:(lia)) as F. pose proof (remT_re ka i j J) as G. pose proof (rem_low ka i j K ltac:(lia)).
  pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)). pose proof (four_pos ka). unfold reG,muL,crK in *. lia.
Qed.
Lemma token_exact ka i j : (3 <= ka)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) -> let a := 2 ^ pK ka in
  5 * tokJ ka i j = 2560*(a*a*a*a) + 120*a + 320*p4 ka + 103 - unitK ka * Yq ka i j.
Proof.
  intros K E a. pose proof (rem_exact ka K i j E) as M. unfold tokJ. rewrite (KR_form ka K). fold a in M |- *.
  pose proof (uK_l ka ltac:(lia)). pose proof (pK_l ka). unfold a. lia.
Qed.
Theorem tokJ_anti ka i j j' : (3 <= ka)%nat -> (2 <= j)%nat -> (j <= j')%nat -> (2 * j' <= i + 2)%nat -> tokJ ka i j' <= tokJ ka i j.
Proof.
  intros K Hj Hjj. induction Hjj as [|j' Hjj IH]; intro Hi; [lia|]. specialize (IH ltac:(lia)).
  pose proof (rem_next ka (i-2) j' K ltac:(lia) ltac:(lia)) as R. replace (i-2+2)%nat with i in R by lia. unfold tokJ in *. lia.
Qed.
Definition capK (ka : nat) : Z := 8 * p4 (PK ka) + 27.
(* The last digit of a price is 1, since its mass is a multiple of four and the shift is 1. *)
Lemma rem_four ka : (3 <= ka)%nat -> forall i j, 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) -> remT ka i j mod 4 = 1.
Proof.
  intros K i j E. pose proof (rem_exact ka K i j E) as M. destruct (Yq_four ka i j E) as (z & Y & _). rewrite Y in M.
  replace (unitK ka * (5916*z)) with (4 * (1479 * (z * unitK ka))) in M by ring.
  pose proof (p4_pred ka ltac:(lia)) as U. rewrite U in M. lia.
Qed.
Theorem tokJ_m12 ka i j : (3 <= ka)%nat -> 8 * Z.of_nat (j - 2) <= 4 * Z.of_nat i - 6 -> tokJ ka i j mod 12 = 11.
Proof.
  intros K E. pose proof (rem_four ka K i j ltac:(lia)). pose proof (size_costs.P_four ka K). unfold tokJ. rewrite (size_costs.KR_R _ (size_costs.regP ka K)). lia.
Qed.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Local Notation P := (PK ka).
Lemma capK_L : capK ka = 6 * Z.of_N (LpN P) + 29.
Proof. clear Hk. unfold capK. pose proof (register_size.L_A P) as L. lia. Qed.
(* A token that is accepted leaves a price in the range of a register. *)
Lemma remT_range i j : 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) -> capK ka <= tokJ ka i j -> 6 <= remT ka i j <= AP P + 1.
Proof.
  intros He Hc. pose proof (rem_low ka i j Hk He) as Lo. rewrite capK_L in Hc. unfold tokJ in *. rewrite (size_costs.KR_R _ (size_costs.regP ka Hk)) in *.
  rewrite (size_costs.AP_R _ (size_costs.regP ka Hk)). lia.
Qed.
Lemma capK_big : 4098 <= capK ka.
Proof.
  rewrite capK_L. pose proof (LpN_lin P). pose proof (pK_big ka). unfold PK, pK in *. lia.
Qed.
End K.
