From L3 Require Import e15_to_e17_bval e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require lin3b1_jump.
Import lin3e83_law lin3e92_crossz lin3b1_jump.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition TA (A u z : Z) : Z :=
  128 * (A * A * A * (4 * A - 15 * (5 * z + 2))) - 96 * (A * A * (5 * z + 2)) + 4 * (A * (5 * z + 2)) + 24 * A + 64 * u + 21 + z.
Lemma pw_add p k : 0 <= p -> 0 <= k -> 2 ^ (p + k) = 2 ^ p * 2 ^ k.
Proof. intros. apply Z.pow_add_r; lia. Qed.
Lemma tokJ_TA ka i j z : (1 <= ka)%nat -> Yq ka i j = 5 * z + 2 -> tokJ ka i j = TA (2 ^ pK ka) (uK ka) z.
Proof.
  intros Hk E. rewrite (tokJ_5 ka i j z E). unfold Bq, TA. cbv zeta. rewrite !p2_pow.
  pose proof (pK_big ka Hk) as Hp. set (p := pK ka) in *.
  replace (4 * p + 9) with (p + p + p + p + 9) by (clear - p;lia). replace (p + 3) with (p + 3) by lia.
  replace (3 * p + 7) with (p + p + p + 7) by lia. replace (2 * p + 5) with (p + p + 5) by lia.
  rewrite !pw_add by lia. change (2 ^ 9) with 512. change (2 ^ 3) with 8. change (2 ^ 7) with 128. change (2 ^ 5) with 32.
  change (2 ^ 2) with 4. ring.
Qed.
Section Ar.
Variables A u z : Z.
Hypothesis HA : 1024 <= A.
Hypothesis Hu : 0 <= u <= A.
Hypothesis Hz : 0 <= z.
Notation Y := (5 * z + 2).
Notation D := (4 * A - 15 * Y).
Lemma ar_AA : 1024 * A <= A * A. Proof. nia. Qed.
Lemma ar_c : 1048576 * A <= A * A * A.
Proof. pose proof ar_AA. assert (X : 1024 * A * A <= A * A * A) by (apply Z.mul_le_mono_nonneg_r; lia). lia. Qed.
Lemma ar_5 : 16 * (A * Y) <= A * A * Y.
Proof. assert (X : 16 * (A * Y) <= A * (A * Y)) by (apply Z.mul_le_mono_nonneg_r; nia). lia. Qed.
Lemma ar_lo k : A <= k * Y -> A * A * A <= k * (A * A * Y).
Proof. intro H. assert (X : A * A * A <= A * A * (k * Y)) by (apply Z.mul_le_mono_nonneg_l; nia). lia. Qed.
Lemma ar_lean : A <= 5 * Y -> 1 <= D ->
  128 * (A * A * A * D) - 26 * (A * A * A) <= TA A u z <= 128 * (A * A * A * D) - 19 * (A * A * A).
Proof.
  intros H HD. unfold TA. pose proof ar_AA as H1.
  pose proof (ar_lo 5 ltac:(lia)) as H4.
  assert (H4' : 15 * (A * A * Y) <= 4 * (A * A * A)).
  { assert (X : A * A * (15 * Y) <= A * A * (4 * A)) by (apply Z.mul_le_mono_nonneg_l; nia). lia. }
  pose proof ar_5 as H5.
  lia.
Qed.
End Ar.
Definition Elean (D : Z) : Z := if D =? 1 then -1 else Z.log2 (D - 1).
Definition KleanZ (p D : Z) : Z := (3 * p + 4 + Elean D) / 2.
Lemma Elean_spec D : 1 <= D -> -1 <= Elean D /\ 2 * D <= 2 ^ (Elean D + 2) /\ (D = 1 \/ (0 <= Elean D /\ 2 ^ Elean D + 1 <= D)).
Proof.
  intro H. unfold Elean. destruct (Z.eqb_spec D 1) as [E|E].
  - subst. split; [lia|]. split; [|left; reflexivity]. reflexivity.
  - pose proof (Z.log2_spec (D - 1) ltac:(lia)) as [L1 L2]. pose proof (Z.log2_nonneg (D - 1)).
    split; [lia|]. split; [|right; split; lia].
    replace (Z.log2 (D - 1) + 2) with (Z.succ (Z.log2 (D - 1)) + 1) by (clear;lia). rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
Qed.
Lemma pow4_2 n : 0 <= n -> 4 ^ n = 2 ^ (2 * n).
Proof. intro H. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. reflexivity. Qed.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation p := (pK ka).
Notation A := (2 ^ pK ka).
Lemma p_big : 211 <= p. Proof. pose proof (pK_big ka ltac:(lia)). lia. Qed.
Lemma A_big : 1024 <= A /\ p < A.
Proof.
  pose proof p_big as Hp. split; [|apply Z.pow_gt_lin_r; lia].
  change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
Qed.
Lemma u_le : 0 <= uK ka <= A.
Proof. pose proof A_big as [_ H]. rewrite (uK_l ka ltac:(lia)). pose proof (pK_l ka). lia. Qed.
Lemma cap_A : capK ka = 128 * (A * A * A * A) + 27.
Proof.
  unfold capK. rewrite p2_pow. pose proof p_big. replace (4 * p + 7) with (p + p + p + p + 7) by lia.
  rewrite !pw_add by lia. change (2 ^ 7) with 128. ring.
Qed.
Definition expZ (i j : nat) : Z := 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
End K.
(* Price at a register contact. A common rule for the high part and
   the low digits, including a signed price and a window ending at A. *)
From Coq Require Import ZArith Lia.
From L3 Require lin3e35_kap.
Import lin3e35_kap lin3e83_law lin3e89_tokj lin3e89_climb lin3e92_crossz lin3e92_inv lin3e701_range.
Local Open Scope Z_scope.
Module Price.
Lemma width k :
  let a := 2^pK k in 4^Z.of_nat (PK k) = 16*(a*a*a*a).
Proof.
  intro a. unfold a. rewrite pow4_2 by lia.
  change 16 with (2^4). unfold PK,pK. rewrite <- !Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma budget k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
  3*deficit k i j + 4*tokJ k i j = 128*4^Z.of_nat (PK k) + 24.
Proof.
  intros K J E. pose proof (tok_div3 k K i j J E) as R.
  rewrite KR_val in R by exact K. unfold KRv in R. rewrite p2_pow in R.
  replace (2^(4*pK k+9)) with (32*4^Z.of_nat (PK k)) in R.
  - unfold deficit, PK, pK in *. lia.
  - rewrite pow4_2 by lia. change 32 with (2^5).
    rewrite <- Z.pow_add_r by lia. f_equal. unfold PK,pK. lia.
Qed.

Definition charge15 a u y :=
  (20*a+1)*(480*a*a-1)*y - 120*a - 320*u - 73.

Lemma amount_exact k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
  15*deficit k i j = 4*charge15 (2^pK k) (uK k) (Yq k i j).
Proof.
  intros K J E. destruct (Yq_form k i j J E) as (z & Y & _).
  pose proof (budget k i j K J E) as B.
  rewrite width, (tokJ_TA k i j z ltac:(lia) Y) in B.
  rewrite Y. unfold TA in B. unfold charge15. ring_simplify in B. ring_simplify. lia.
Qed.

(* Dividing d by 2560*a^3 gives y plus a positive error below y/(20*a).
   Since n*y is an integer, n*y < b*a leaves at least one unit of room.
   Both inequalities retain the margin needed at the cascade. *)
Section Rounding.
Variables a u y d x : Z.
Hypotheses (A : 1024 <= a) (U : 0 <= u <= a) (Y : 2 <= y).
Hypotheses (X : x = 16*(a*a*a*a)) (D : 15*d = 4*charge15 a u y).

Lemma bounds : 2560*(a*a*a*y) + 1024*a <= d < 2560*(a*a*a*y) + 128*(a*a*y).
Proof.
  assert (T : 1024*y <= a*y) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (P : a*2 <= a*y) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Q : 1024*(a*y) <= a*a*y).
  { rewrite <- Z.mul_assoc. apply Z.mul_le_mono_nonneg_r; lia. }
  unfold charge15 in D. ring_simplify in D. lia.
Qed.

Lemma below n b : 1<=n -> n*y < b*a ->
  n*d + 128*(20-b)*(a*a*a) <= 160*b*x.
Proof.
  intros N B. destruct bounds as [_ H]. rewrite X.
  pose proof (Z.mul_le_mono_nonneg_l _ _ n ltac:(lia) (Z.lt_le_incl _ _ H)) as R.
  assert (L : a*a*a*(n*y) <= a*a*a*(b*a-1))
    by (apply Z.mul_le_mono_nonneg_l; nia).
  assert (M : a*a*(n*y) <= a*a*(b*a))
    by (apply Z.mul_le_mono_nonneg_l; nia).
  ring_simplify in R. ring_simplify in L. ring_simplify in M. ring_simplify. lia.
Qed.

Lemma above n b : 1<=n -> b*a <= n*y ->
  160*b*x + 1024*n*a <= n*d.
Proof.
  intros N B. destruct bounds as [H _]. rewrite X.
  pose proof (Z.mul_le_mono_nonneg_l _ _ n ltac:(lia) H) as R.
  assert (L : a*a*a*(b*a) <= a*a*a*(n*y))
    by (apply Z.mul_le_mono_nonneg_l; nia).
  ring_simplify in R. ring_simplify in L. ring_simplify. lia.
Qed.
End Rounding.

Section Contact.
Variables k i j : nat.
Hypotheses (K : (3<=k)%nat) (J : (2<=j)%nat) (E : expOK i j).
Local Notation a := (2^pK k).
Local Notation y := (Yq k i j).
Local Notation x := (4^Z.of_nat (PK k)).
Local Notation d := (deficit k i j).

Theorem compare_price :
  1024 <= a <= a*a*a /\
  (forall n b, 1<=n -> n*y < b*a ->
    n*d + 128*(20-b)*(a*a*a) <= 160*b*x) /\
  (forall n b, 1<=n -> b*a <= n*y ->
    160*b*x + 1024*n*a <= n*d).
Proof.
  destruct (A_big k K) as [A _]. pose proof (u_le k K) as U.
  destruct (Yq_form k i j J E) as (z & F & G). assert (Y : 2<=y) by lia.
  pose proof (amount_exact k i j K J E) as D.
  split; [pose proof (ar_c a A); lia |].
  split; [exact (below a _ _ _ _ A U Y (width k) D) |
          exact (above a _ _ _ _ A U Y (width k) D)].
Qed.

(* The comparison works at equality too. The short merge needs no
   separate divisibility argument at the price 11/75. *)
Theorem full_or_short :
  15*d <= 352*x <-> 75*y < 11*a.
Proof.
  destruct compare_price as (C & L & H). split.
  - intros B. destruct (Z_lt_ge_dec (75*y) (11*a)); [assumption|].
    pose proof (H 75 11 ltac:(lia) ltac:(lia)). lia.
  - intro B. pose proof (L 75 11 ltac:(lia) B). lia.
Qed.

Theorem cascade : 75*y < 16*a -> a <= 5*y ->
  100*(a*a*a) <= 512*x-15*d /\ 32*x + 1024*a <= d.
Proof.
  intros U V. destruct compare_price as (C & L & H).
  pose proof (L 75 16 ltac:(lia) U).
  pose proof (H 5 1 ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem wide : 28*y < a -> d <= 6*x.
Proof.
  intro B. destruct compare_price as (C & L & _).
  pose proof (L 28 1 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia.
Qed.

(* The same two comparisons settle the three token tests. *)
Theorem token_tests :
  (capK k<=tokJ k i j <-> 5*y<a) /\
  (tokJ k i j<=14 <-> 4*a<=15*y) /\
  (500*(a*a*a*a)+6<=tokJ k i j <-> 160*y<a).
Proof.
  destruct compare_price as (C & L & H).
  pose proof (budget k i j K J E). pose proof (width k).
  rewrite cap_A by exact K. split; [|split].
  - destruct (Z_lt_ge_dec (5*y) a).
    + pose proof (L 5 1 ltac:(lia) ltac:(lia)). lia.
    + pose proof (H 5 1 ltac:(lia) ltac:(lia)). lia.
  - destruct (Z_lt_ge_dec (15*y) (4*a)).
    + pose proof (L 15 4 ltac:(lia) ltac:(lia)). lia.
    + pose proof (H 15 4 ltac:(lia) ltac:(lia)). lia.
  - destruct (Z_lt_ge_dec (160*y) a).
    + pose proof (L 160 1 ltac:(lia) ltac:(lia)). lia.
    + pose proof (H 160 1 ltac:(lia) ltac:(lia)). lia.
Qed.
End Contact.

(* One digit rule. The coefficient of y is -1 modulo a. No size or
   sign assumptions about the current register contents are needed. *)
Lemma digits k i j m : (3<=k)%nat -> (2<=j)%nat -> expOK i j -> (m|2^pK k) ->
  exists q, 15*(3*Z.of_nat (PK k)+4+remT k i j) =
    -(Yq k i j + 320*uK k + 73) + m*q.
Proof.
  intros K J E [b B].
  pose proof (amount_exact k i j K J E) as F.
  unfold charge15,deficit in F. rewrite B in F.
  exists (b*((480*(b*m)*(20*(b*m)+1)-20)*Yq k i j-120)).
  ring_simplify in F. ring_simplify. lia.
Qed.

End Price.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation p := (pK ka).
Notation A := (2 ^ pK ka).
Theorem cross_Y i j : (2 <= j)%nat -> 0 <= expZ i j -> (capK ka <= tokJ ka i j <-> 5 * Yq ka i j < A).
Proof. intros J E. pose proof (Price.token_tests ka i j Hk J E) as R. exact (proj1 R). Qed.
Theorem full_Y i j : (2 <= j)%nat -> 0 <= expZ i j -> (tokJ ka i j <= 14 <-> 4 * A <= 15 * Yq ka i j).
Proof. intros J E. pose proof (Price.token_tests ka i j Hk J E) as R. exact (proj1 (proj2 R)). Qed.
Theorem band_Y i j : (2 <= j)%nat -> 0 <= expZ i j ->
  (500 * (A * A * A * A) + 6 <= tokJ ka i j <-> 160 * Yq ka i j < A).
Proof. intros J E. pose proof (Price.token_tests ka i j Hk J E) as R. exact (proj2 (proj2 R)). Qed.
Definition Klean (i j : nat) : nat := Z.to_nat (KleanZ p (4 * A - 15 * Yq ka i j)).
Theorem lean_Y i j : (2 <= j)%nat -> 0 <= expZ i j -> A <= 5 * Yq ka i j -> 15 * Yq ka i j < 4 * A ->
  let K := Klean i j in
  2 * 4 ^ Z.of_nat (S K) + 27 <= tokJ ka i j /\ tokJ ka i j <= 24 * Z.of_N (LpN K) - 42 * Z.of_nat K - 319 /\
  3 * p + 2 <= 2 * Z.of_nat K /\ Z.of_nat K <= 2 * p + 1.
Proof.
  intros Hj He H5 H15 K. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz). pose proof (A_big ka Hk) as [HA HpA]. pose proof (p_big ka Hk) as Hp.
  unfold K, Klean. rewrite (tokJ_TA ka i j z ltac:(lia) Ez), Ez. rewrite Ez in H5, H15.
  set (D := 4 * A - 15 * (5 * z + 2)).
  assert (HD : 1 <= D) by (unfold D; lia).
  pose proof (ar_lean A (uK ka) z HA (u_le ka Hk) Hz H5 HD) as [B1 B2]. fold D in B1, B2.
  destruct (Elean_spec D HD) as (E1 & E2 & E3). set (E := Elean D) in *.
  assert (EP : E <= p - 1).
  { assert (X : 2 ^ (E + 2) <= 2 ^ (p + 1)); [|apply Z.pow_le_mono_r_iff in X; lia].
    destruct E3 as [E3|[E3 E4]].
    - unfold E, Elean. rewrite E3. cbn [Z.eqb Pos.eqb]. apply Z.pow_le_mono_r; lia.
    - unfold E, Elean. destruct (Z.eqb_spec D 1) as [X|X]; [apply Z.pow_le_mono_r; lia|].
      assert (L : Z.log2 (D - 1) < p) by (apply Z.log2_lt_pow2; unfold D; lia). apply Z.pow_le_mono_r; lia. }
  unfold KleanZ. fold E. set (KZ := (3 * p + 4 + E) / 2).
  assert (HK : 2 * KZ <= 3 * p + 4 + E <= 2 * KZ + 1) by (unfold KZ; pose proof (Z.div_mod (3 * p + 4 + E) 2 ltac:(clear;lia)); pose proof (Z.mod_pos_bound (3 * p + 4 + E) 2 ltac:(clear;lia)); (clear - E E1 H0 Hp;lia)).
  rewrite Z2Nat.id by lia. replace (Z.of_nat (S (Z.to_nat KZ))) with (KZ + 1) by lia.
  rewrite pow4_2 by lia.
  set (c3 := A * A * A) in *.
  assert (Ec3 : c3 = 2 ^ (3 * p)).
  { unfold c3. replace (3 * p) with (p + p + p) by lia. rewrite !pw_add by (clear - E E1 Hp;lia). reflexivity. }
  pose proof (ar_c A HA) as Hc. fold c3 in Hc.
  assert (Br : 2 ^ (3 * p + 7 + E) + 27 <= TA A (uK ka) z /\ TA A (uK ka) z <= 2 ^ (3 * p + 8 + E) - 19 * c3).
  { destruct E3 as [E3|[E3 E4]].
    - assert (EE : E = -1) by (unfold E, Elean; rewrite E3; reflexivity). rewrite EE.
      replace (3 * p + 7 + -1) with (3 * p + 6) by lia. replace (3 * p + 8 + -1) with (3 * p + 7) by lia.
      rewrite !pw_add by (clear - E E1 EE Hp;lia). rewrite <- Ec3. change (2 ^ 6) with 64. change (2 ^ 7) with 128. rewrite E3 in B1, B2. lia.
    - replace (3 * p + 7 + E) with (3 * p + E + 7) by lia. replace (3 * p + 8 + E) with (3 * p + (E + 2) + 6) by lia.
      rewrite !pw_add by (clear - E E1 E3 Hp;lia). rewrite <- Ec3. change (2 ^ 7) with 128. change (2 ^ 6) with 64.
      assert (X1 : c3 * (2 ^ E + 1) <= c3 * D) by (apply Z.mul_le_mono_nonneg_l; (clear - D E E1 E4 HA Hp c3;lia)).
      assert (E2' : 2 * D <= 4 * 2 ^ E) by (rewrite Z.pow_add_r in E2 by (clear - E E3;lia); change (2 ^ 2) with 4 in E2; (clear - D E E2;lia)).
      assert (X2 : c3 * (2 * D) <= c3 * (4 * 2 ^ E)) by (apply Z.mul_le_mono_nonneg_l; (clear - D E E1 E2' HA Hp c3;lia)).
      change (2 ^ 2) with 4. lia. }
  destruct Br as [Br1 Br2].
  assert (M1 : 2 ^ (2 * (KZ + 1)) * 2 <= 2 ^ (3 * p + 7 + E)).
  { replace (2 ^ (2 * (KZ + 1)) * 2) with (2 ^ (2 * (KZ + 1) + 1)) by (rewrite Z.pow_add_r by (clear - E E1 Hp KZ;lia); reflexivity). apply Z.pow_le_mono_r; lia. }
  assert (M2 : 2 ^ (3 * p + 8 + E) <= 8 * 2 ^ (2 * (KZ + 1))).
  { replace (8 * 2 ^ (2 * (KZ + 1))) with (2 ^ (2 * (KZ + 1) + 3)) by (rewrite Z.pow_add_r by (clear - E E1 Hp KZ;lia); change (2 ^ 3) with 8; ring). apply Z.pow_le_mono_r; lia. }
  pose proof (lin3e17_law.LpN_Z (Z.to_nat KZ)) as EL. replace (Z.of_nat (S (Z.to_nat KZ))) with (KZ + 1) in EL by (clear - E E1 Hp KZ;lia).
  rewrite pow4_2 in EL by (clear - E E1 Hp KZ;lia).
  split; [(clear - Br1 E E1 Hp KZ M1;lia)|]. split; [|(clear - E E1 EP Hp KZ;lia)]. clear - Br2 D E E1 E3 EL EP HA Hc Hp HpA KZ M2 c3;lia.
Qed.
Lemma Yq_i2 i j : 0 <= expZ i j -> Yq ka (i + 2) j = 256 * Yq ka i j.
Proof.
  unfold expZ. intro He. unfold Yq. rewrite !p2_pow.
  replace (4 * Z.of_nat (i + 2) - 6 - 8 * Z.of_nat (j - 2)) with (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) + 8) by lia.
  rewrite pw_add by lia. change (2 ^ 8) with 256. ring.
Qed.
Lemma Yq_j1 i j : (2 <= j)%nat -> 0 <= expZ i (S j) -> 256 * Yq ka i (S j) = 1021 * Yq ka i j.
Proof.
  unfold expZ. intros Hj He. unfold Yq. rewrite !p2_pow.
  replace (4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) with (4 * Z.of_nat i - 6 - 8 * Z.of_nat (S j - 2) + 8) by lia.
  rewrite pw_add by lia. change (2 ^ 8) with 256.
  replace (Z.of_nat (S j - 2)) with (Z.of_nat (j - 2) + 1) by lia. rewrite Z.pow_add_r by lia. ring.
Qed.
Lemma Yq_pos i j : (2 <= j)%nat -> 0 <= expZ i j -> 2 <= Yq ka i j.
Proof. intros Hj He. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz). lia. Qed.
End K.
