(* The three comparisons of a token, crossing, merge and lean, as comparisons of an amount with the scale. *)
From L3 Require token_formula token_window pair_turn.
From Coq Require Import Lia List Arith NArith ZArith Bool.
Import token_formula token_window register_size.
Local Open Scope Z_scope.
Lemma pow4_2 n : 0 <= n -> 4 ^ n = 2 ^ (2 * n).
Proof. intro H. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. reflexivity. Qed.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation p := (pK ka).
Notation A := (2 ^ pK ka).
Lemma p_big : 211 <= p. Proof. pose proof (pK_big ka). lia. Qed.
(* The size of a = 2^pK at every level. *)
Lemma A_big : 1048576 <= A /\ 64*p <= A.
Proof.
  pose proof p_big as P. split; [change 1048576 with (2^20); apply Z.pow_le_mono_r; lia|].
  replace p with (7+(p-7)) at 2 by lia. rewrite Z.pow_add_r by lia. pose proof (Z.pow_gt_lin_r 2 (p-7) ltac:(lia) ltac:(lia)). change (2^7) with 128. lia.
Qed.
Lemma u_le : 0 <= p4 ka <= A.
Proof. pose proof A_big as [_ H]. rewrite (uK_l ka ltac:(lia)). pose proof (pK_l ka). lia. Qed.
Lemma cap_A : capK ka = 128 * (A * A * A * A) + 27.
Proof. unfold capK. rewrite token_window.width. ring. Qed.
Definition expZ (i j : nat) : Z := 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
End K.
(* One rule for every test of a token. *)
From Coq Require Import ZArith Lia.
From L3 Require size_level.
Import size_level token_formula token_window pair_turn.
Local Open Scope Z_scope.
Module Price.
Lemma half_width k : register_size.p4 (P0K k) = 2^pK k*2^pK k.
Proof. rewrite register_size.p4_eq, pow4_2, <-Z.pow_add_r by (unfold pK; lia). f_equal. unfold pK. lia. Qed.
Section Contact.
Variables k i j : nat.
Hypotheses (K : (3<=k)%nat) (E : expOK i j).
Local Notation a := (2^pK k).
Local Notation y := (Yq k i j).
Local Notation T := (tokJ k i j).
(* One band for the token: up to an error between 95 and 96 times a*a*y it is 128*a^3*(4*a-15*y). *)
Theorem token_band : let c := 128*(a*a*a*(4*a-15*y)) in c-96*(a*a*y)+6 <= T <= c-95*(a*a*y).
Proof.
  pose proof (token_window.token_exact k i j K E) as D. unfold unitK in D. cbv zeta in D.
  destruct (A_big k K) as [A _]. pose proof (u_le k K) as U. pose proof (token_formula.Yq_low k i j E) as Y.
  revert D A U Y. generalize T a y (p4 k). clear. intros t a y u D A U Y c. unfold c.
  assert (1024*(a*y) <= a*a*y) by (rewrite <-Z.mul_assoc; apply Z.mul_le_mono_nonneg_r; nia).
  assert (12*a <= a*y /\ 1024*y <= a*y) by (clear - A Y; nia). lia.
Qed.
(* The test n*y < b*a against the token. Both numbers are whole, so n*y < b*a leaves one unit of
   room, 1920*a^3, and the error takes at most 96*b*a^3 of it. *)
Theorem compare n b : 1<=n -> 1<=b<=11 ->
  (n*y < b*a -> 128*(4*n-15*b)*(a*a*a*a) + 800*(a*a*a) <= n*(T-6)) /\
  (b*a <= n*y -> n*T + 95*(a*a*a) <= 128*(4*n-15*b)*(a*a*a*a)).
Proof.
  intros N B. pose proof token_band as [L H]. destruct (A_big k K) as [A _].
  revert L H A. generalize T a y. clear - N B. intros t a y L H A. assert (P:0<=a*a) by nia. assert (Q:0<=a*a*a) by nia.
  apply (Z.mul_le_mono_nonneg_l _ _ n ltac:(lia)) in L, H. split; intro R.
  - pose proof (Z.mul_le_mono_nonneg_l _ _ _ Q (proj1 (Z.lt_le_pred _ _) R)). pose proof (Z.mul_le_mono_nonneg_l _ _ _ P (Z.lt_le_incl _ _ R)).
    pose proof (Z.mul_le_mono_nonneg_r b 11 _ Q ltac:(lia)). lia.
  - pose proof (Z.mul_le_mono_nonneg_l _ _ _ Q R). pose proof (Z.mul_le_mono_nonneg_l _ _ _ P R). pose proof (Z.mul_le_mono_nonneg_r 1 b _ Q ltac:(lia)). lia.
Qed.
(* The comparison works at equality too. The short merge needs no
   separate divisibility argument at the price 11/75. *)
Theorem full_or_short : 15*(12*Z.of_nat (PK k)+16+4*remT k i j) <= 352*p4 (PK k) <-> 75*y < 11*a.
Proof.
  pose proof (compare 75 11 ltac:(lia) ltac:(lia)) as [L H]. pose proof (tok_div3 k i j) as R. rewrite (KR_form k K) in R. rewrite width.
  destruct (A_big k K) as [A _]. assert (1048576*(a*a*a)<=a*a*a*a) by nia. assert (1048576<=a*a*a) by nia. unfold PK, pK in *. lia.
Qed.
(* The three token tests. *)
Theorem token_tests : (capK k<=T <-> 5*y<a) /\ (T<=14 <-> 4*a<=15*y) /\ (500*(a*a*a*a)+6<=T <-> 160*y<a).
Proof.
  destruct (A_big k K) as [A _]. assert (1024<=a*a*a) by (clear - A; nia). rewrite cap_A by exact K.
  pose proof (compare 5 1 ltac:(lia) ltac:(lia)). pose proof (compare 15 4 ltac:(lia) ltac:(lia)). pose proof (compare 160 1 ltac:(lia) ltac:(lia)). lia.
Qed.
(* A token that is used up, and a lean one. *)
Lemma full_room : y<=a -> 4*a<=15*y -> 3*(a*a)<=14-T<=3072*(a*a*a*a).
Proof.
  intros L H. pose proof token_band as B. destruct (A_big k K) as [A _]. pose proof (token_formula.Yq_low k i j E) as Y.
  revert B A Y L H. generalize T a y. clear. intros t a y B A Y L H. cbv zeta in B. assert (P:0<=a*a) by nia. assert (Q:1024*(a*a)<=a*a*a) by nia. assert (1024*(a*a*a)<=a*a*a*a) by nia.
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ P Y). pose proof (Z.mul_le_mono_nonneg_l _ _ _ P L).
  pose proof (Z.mul_le_mono_nonneg_l _ _ (a*a*a) ltac:(lia) L). pose proof (Z.mul_le_mono_nonneg_l _ _ (a*a*a) ltac:(lia) H). lia.
Qed.
Lemma lean_room : a<=5*y -> 15*y<4*a -> let c := 128*(a*a*a*(4*a-15*y)) in c-26*(a*a*a) <= T <= c-19*(a*a*a).
Proof.
  intros L H. pose proof token_band as B. destruct (A_big k K) as [A _].
  pose proof (Z.mul_le_mono_nonneg_l _ _ (a*a) ltac:(nia) L). pose proof (Z.mul_le_mono_nonneg_l _ _ (a*a) ltac:(nia) (Z.lt_le_incl _ _ H)). lia.
Qed.
End Contact.

End Price.
(* Each test by itself. *)
Lemma cross_Y k : (3<=k)%nat -> forall i j, 0 <= expZ i j -> (capK k <= tokJ k i j <-> 5 * Yq k i j < 2^pK k).
Proof. intros K i j E. exact (proj1 (Price.token_tests k i j K E)). Qed.
Lemma full_Y k : (3<=k)%nat -> forall i j, 0 <= expZ i j -> (tokJ k i j <= 14 <-> 4 * 2^pK k <= 15 * Yq k i j).
Proof. intros K i j E. exact (proj1 (proj2 (Price.token_tests k i j K E))). Qed.
Lemma band_Y k : (3<=k)%nat -> forall i j, 0 <= expZ i j -> let a := 2^pK k in (500*(a*a*a*a)+6 <= tokJ k i j <-> 160 * Yq k i j < a).
Proof. intros K i j E. exact (proj2 (proj2 (Price.token_tests k i j K E))). Qed.
