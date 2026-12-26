From Coq Require Import Lia List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e83_law lin3e332_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The tokens lin3e332_fast.quick ka i j have about 4 p bits.  Here: an interval of width 2 at scale 2^E, E = 4 p + 9 - 96,
   and the residue mod 12 (the same for all tokens), without ever building the token. *)
Lemma shl_lo x k E : 0 <= x -> 0 <= E -> 0 <= E + k -> Z.shiftl x k * 2 ^ E <= x * 2 ^ (E + k).
Proof.
  intros Hx HE Hk. destruct (Z.le_gt_cases 0 k) as [K|K].
  - rewrite Z.shiftl_mul_pow2, Z.pow_add_r by lia. apply Z.eq_le_incl. ring.
  - rewrite Z.shiftl_div_pow2 by lia. assert (EE : 2 ^ E = 2 ^ (E + k) * 2 ^ - k) by (rewrite <- Z.pow_add_r by lia; f_equal; lia). rewrite EE. clear EE.
    pose proof (Z.mul_div_le x (2 ^ - k) ltac:(apply Z.pow_pos_nonneg; lia)) as H.
    pose proof (Z.pow_nonneg 2 (E + k) ltac:(lia)) as N. generalize dependent (2 ^ (E + k)). generalize dependent (2 ^ - k). intros a H b N.
    replace (x / a * (b * a)) with (a * (x / a) * b) by ring. apply Z.mul_le_mono_nonneg_r; [exact N|exact H].
Qed.
Lemma shl_hi x k E : 0 <= x -> 0 <= E -> 0 <= E + k -> x * 2 ^ (E + k) <= (Z.shiftl x k + 1) * 2 ^ E.
Proof.
  intros Hx HE Hk. destruct (Z.le_gt_cases 0 k) as [K|K].
  - rewrite Z.shiftl_mul_pow2, Z.pow_add_r by lia. pose proof (Z.pow_nonneg 2 E ltac:(lia)). lia.
  - rewrite Z.shiftl_div_pow2 by lia. replace (2 ^ E) with (2 ^ (E + k) * 2 ^ - k) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    pose proof (Z.mul_succ_div_gt x (2 ^ - k) ltac:(apply Z.pow_pos_nonneg; lia)) as H.
    pose proof (Z.pow_nonneg 2 (E + k) ltac:(lia)) as N. generalize dependent (2 ^ (E + k)). generalize dependent (2 ^ - k). intros a H b N.
    replace ((x / a + 1) * (b * a)) with (a * Z.succ (x / a) * b) by (unfold Z.succ; ring). apply Z.mul_le_mono_nonneg_r; [exact N|lia].
Qed.
(* rounded powers: lo * 2^(10 u) <= 1021^u * 2^128 <= hi * 2^(10 u) *)
Fixpoint lad (n : nat) (lo hi : Z) : list (Z * Z) :=
  match n with O => [] | S k => (lo, hi) :: lad k (Z.shiftr (1021 * lo) 10) (Z.shiftr (1021 * hi) 10 + 1) end.
Lemma lad_ok n : forall u0 lo hi, 0 <= u0 -> 0 <= lo -> lo * 2 ^ (10 * u0) <= 1021 ^ u0 * 2 ^ 128 <= hi * 2 ^ (10 * u0) ->
  forall j a b, nth_error (lad n lo hi) j = Some (a, b) ->
  0 <= a /\ a * 2 ^ (10 * (u0 + Z.of_nat j)) <= 1021 ^ (u0 + Z.of_nat j) * 2 ^ 128 <= b * 2 ^ (10 * (u0 + Z.of_nat j)).
Proof.
  induction n as [|n IH]; intros u0 lo hi H0 HL H j a b E; [destruct j; discriminate|].
  destruct j as [|j]; cbn [lad nth_error] in E.
  - injection E as <- <-. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. split; [exact HL|exact H].
  - replace (u0 + Z.of_nat (S j)) with ((u0 + 1) + Z.of_nat j) by lia. refine (IH (u0 + 1) _ _ _ _ _ j a b E); [lia| |].
    + apply Z.shiftr_nonneg. lia.
    + rewrite !Z.shiftr_div_pow2 by lia. replace (10 * (u0 + 1)) with (10 * u0 + 10) by ring. rewrite !Z.pow_add_r by lia.
      change (1021 ^ 1) with 1021. change (2 ^ 10) with 1024. pose proof (Z.pow_pos_nonneg 2 (10 * u0) ltac:(lia) ltac:(lia)) as P.
      set (T := 2 ^ (10 * u0)) in *. set (Y := 1021 ^ u0 * 2 ^ 128) in *.
      replace (1021 ^ u0 * 1021 * 2 ^ 128) with (1021 * Y) by (unfold Y; ring). clearbody T Y.
      pose proof (Z.mul_div_le (1021 * lo) 1024 ltac:(lia)) as A. pose proof (Z.mul_succ_div_gt (1021 * hi) 1024 ltac:(lia)) as B.
      split.
      * replace (1021 * lo / 1024 * (T * 1024)) with (1024 * (1021 * lo / 1024) * T) by ring.
        apply Z.le_trans with (1021 * lo * T); [apply Z.mul_le_mono_nonneg_r; lia|]. lia.
      * replace ((1021 * hi / 1024 + 1) * (T * 1024)) with (1024 * Z.succ (1021 * hi / 1024) * T) by (unfold Z.succ; ring).
        apply Z.le_trans with (1021 * hi * T); [lia|apply Z.mul_le_mono_nonneg_r; lia].
Qed.
Definition ladT (n : nat) := lad n (2 ^ 128) (2 ^ 128).
Lemma ladT_ok n j a b : nth_error (ladT n) j = Some (a, b) ->
  0 <= a /\ a * 2 ^ (10 * Z.of_nat j) <= 1021 ^ Z.of_nat j * 2 ^ 128 <= b * 2 ^ (10 * Z.of_nat j).
Proof.
  intro E. refine (lad_ok n 0 _ _ _ _ _ j a b E); [lia|apply Z.pow_nonneg; lia|]. change (10 * 0) with 0. rewrite Z.mul_1_r, Z.mul_1_l. lia.
Qed.
Lemma assoc4 (a b c d : Z) : a * b * (c * d) = a * (b * c) * d. Proof. ring. Qed.
Definition EB (p : Z) : Z := 4 * p - 87.
(* the residue *)
Lemma pow2_60 q : 0 <= q -> 2 ^ (4 * q + 2) mod 60 = 4.
Proof.
  intro H. rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 4) with 16. change (2 ^ 2) with 4. revert q H. apply natlike_ind; [reflexivity|].
  intros q H IH. rewrite Z.pow_succ_r by lia. replace (16 * 16 ^ q * 4) with (16 * (16 ^ q * 4)) by ring.
  rewrite <- Z.mul_mod_idemp_r, IH by lia. reflexivity.
Qed.
Lemma pow1021_60 u : 0 <= u -> 1021 ^ u mod 60 = 1.
Proof.
  revert u. apply natlike_ind; [reflexivity|]. intros u H IH. rewrite Z.pow_succ_r by lia. rewrite <- Z.mul_mod_idemp_r, IH by lia. reflexivity.
Qed.
Lemma div5_12 a : (a / 5) mod 12 = (a mod 60) / 5.
Proof. pose proof (Z.div_mod a 60 ltac:(lia)). pose proof (Z.mod_pos_bound a 60 ltac:(lia)). lia. Qed.
Lemma pow2_12 n : 2 <= n -> exists q, 2 ^ n = 4 * q.
Proof. intro H. exists (2 ^ (n - 2)). replace n with (2 + (n - 2)) at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity. Qed.
Lemma small_ones Q S y KK : 2 ^ 200 <= Q -> S * 2 ^ 96 = 2 * (Q * (Q * (Q * Q))) -> 0 <= y -> 0 <= KK <= 2 ^ 100 -> 30 * (y * (Q * (Q * Q))) <= 2 ^ 180 * S ->
  6 * (y * (Q * Q)) <= S /\ 6 * Q + y * Q + (KK + y) / 5 <= S /\ 0 <= (KK + y) / 5.
Proof.
  intros HQ HS Hy HK HY. assert (Q0 : 0 < Q) by lia.
  assert (Q2 : 0 < Q * Q) by (apply Z.mul_pos_pos; lia). assert (Q3 : 0 < Q * (Q * Q)) by (apply Z.mul_pos_pos; lia).
  assert (A1 : 2 ^ 100 * (Q * (Q * Q)) <= S).
  { assert (2 ^ 200 * (Q * (Q * Q)) <= Q * (Q * (Q * Q))) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (A2 : y <= 2 ^ 85 * Q).
  { apply (Z.mul_le_mono_pos_r _ _ _ Q3). replace (2 ^ 85 * Q * (Q * (Q * Q))) with (2 ^ 85 * (Q * (Q * (Q * Q)))) by ring. lia. }
  assert (A3 : y * (Q * Q) <= 2 ^ 85 * (Q * (Q * Q))).
  { replace (2 ^ 85 * (Q * (Q * Q))) with (2 ^ 85 * Q * (Q * Q)) by ring. apply Z.mul_le_mono_nonneg_r; lia. }
  assert (A4 : 1 * Q <= Q * Q) by (apply Z.mul_le_mono_nonneg_r; lia). assert (A5 : 1 * (Q * Q) <= Q * (Q * Q)) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (A6 : y * Q <= 2 ^ 85 * (Q * Q)).
  { replace (2 ^ 85 * (Q * Q)) with (2 ^ 85 * Q * Q) by ring. apply Z.mul_le_mono_nonneg_r; lia. }
  repeat split; [lia|lia|apply Z.div_pos; [clear - Hy HK; lia|reflexivity]].
Qed.
Lemma pows p : 200 <= p -> let Q := 2 ^ (p + 2) in
  2 ^ (4 * p + 9) = 2 ^ 96 * 2 ^ (4 * p - 87) /\ 2 ^ (p + 3) = 2 * Q /\ 2 ^ (3 * p + 7) = 2 * (Q * (Q * Q)) /\
  2 ^ (2 * p + 5) = 2 * (Q * Q) /\ 2 ^ (4 * p - 87) * 2 ^ 96 = 2 * (Q * (Q * (Q * Q))).
Proof.
  intros H Q. assert (H2 : 0 <= p + 2) by lia. assert (H1 : 0 <= 1) by lia.
  assert (E1 : 2 ^ (4 * p + 9) = 2 ^ 96 * 2 ^ (4 * p - 87)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (D2 : 2 ^ (p + 2 + (p + 2)) = Q * Q) by (apply Z.pow_add_r; exact H2). assert (N2 : 0 <= p + 2 + (p + 2)) by lia.
  repeat split.
  - exact E1.
  - replace (p + 3) with (1 + (p + 2)) by ring. rewrite Z.pow_add_r by assumption. reflexivity.
  - replace (3 * p + 7) with (1 + ((p + 2) + ((p + 2) + (p + 2)))) by ring. rewrite Z.pow_add_r, (Z.pow_add_r 2 (p + 2)), D2 by lia. reflexivity.
  - replace (2 * p + 5) with (1 + ((p + 2) + (p + 2))) by ring. rewrite Z.pow_add_r, D2 by lia. reflexivity.
  - rewrite Z.mul_comm, <- E1. replace (4 * p + 9) with (1 + ((p + 2) + ((p + 2) + ((p + 2) + (p + 2))))) by ring.
    rewrite Z.pow_add_r, (Z.pow_add_r 2 (p + 2)), (Z.pow_add_r 2 (p + 2)), D2 by lia. reflexivity.
Qed.
Section Tok.
Variable ka : nat.
Let p := pK ka.
Let A := 1479 * cqK ka.
Let KK := 320 * uK ka + 103.
Hypothesis Hp : 200 <= p.
Hypothesis HK : 0 <= KK <= 2 ^ 100.
Hypothesis HA : 0 <= A.

Definition ev (n : Z) : Z := if Z.even n then 4 else 8.
Definition tmod : Z :=
  (ev (4 * p + 9) + 3 * ev (p + 3) - (15 * ev (3 * p + 7) + 3 * ev (2 * p + 5) - ev (p + 2)) * (4 * A) + (KK + 4 * A) mod 60 / 5) mod 12.
Lemma ev_ok n : 2 <= n -> 2 ^ n mod 12 = ev n.
Proof.
  intro H. unfold ev. rewrite (Z.div2_odd n) at 1. rewrite <- Z.negb_odd. rewrite Z.div2_div. pose proof (Z.div_mod n 2 ltac:(lia)) as D.
  assert (P : forall q, 0 <= q -> 2 ^ (2 * (q + 1)) mod 12 = 4).
  { apply natlike_ind; [reflexivity|]. intros q Hq IH. replace (2 * (Z.succ q + 1)) with (2 + 2 * (q + 1)) by lia. rewrite Z.pow_add_r by lia.
    rewrite <- Z.mul_mod_idemp_r, IH by lia. reflexivity. }
  specialize (P (n / 2 - 1) ltac:(lia)). replace (n / 2 - 1 + 1) with (n / 2) in P by lia.
  destruct (Z.odd n); cbn [Z.b2z negb].
  - rewrite Z.pow_add_r by lia. rewrite <- Z.mul_mod_idemp_l, P by lia. reflexivity.
  - rewrite Z.add_0_r. exact P.
Qed.
Lemma ev_ex n : 2 <= n -> exists q, 2 ^ n = 12 * q + ev n.
Proof. intro H. exists (2 ^ n / 12). rewrite <- (ev_ok n H). apply Z.div_mod. lia. Qed.
Lemma y_mod u s : 0 <= u -> (exists q, 0 <= q /\ s = 4 * q + 2) -> exists k, A * 1021 ^ u * 2 ^ s = 60 * k + 4 * A.
Proof.
  intros Hu (q & Hq & ->). pose proof (Z.div_mod (2 ^ (4 * q + 2)) 60 ltac:(lia)) as D. rewrite (pow2_60 q Hq) in D.
  pose proof (Z.div_mod (1021 ^ u) 60 ltac:(lia)) as B. rewrite (pow1021_60 u Hu) in B.
  set (a := 2 ^ (4 * q + 2) / 60) in *. set (b := 1021 ^ u / 60) in *. rewrite D, B. exists (A * (60 * b * a + 4 * b + a)). ring.
Qed.
Lemma tmod_ok y : (exists k, y = 60 * k + 4 * A) ->
  (2 ^ (4 * p + 9) + 3 * 2 ^ (p + 3) - (15 * y * 2 ^ (3 * p + 7) + 3 * y * 2 ^ (2 * p + 5) - y * 2 ^ (p + 2)) + (KK + y) / 5) mod 12 = tmod.
Proof.
  intros (k & ->). unfold tmod.
  destruct (ev_ex (4 * p + 9) ltac:(lia)) as (q1 & ->). destruct (ev_ex (p + 3) ltac:(lia)) as (q2 & ->).
  destruct (ev_ex (3 * p + 7) ltac:(lia)) as (q3 & ->). destruct (ev_ex (2 * p + 5) ltac:(lia)) as (q4 & ->). destruct (ev_ex (p + 2) ltac:(lia)) as (q5 & ->).
  generalize (ev (4 * p + 9)) (ev (p + 3)) (ev (3 * p + 7)) (ev (2 * p + 5)) (ev (p + 2)). intros e1 e2 e3 e4 e5.
  assert (E : (KK + (60 * k + 4 * A)) / 5 = 12 * (k + (KK + 4 * A) / 60) + (KK + 4 * A) mod 60 / 5).
  { pose proof (Z.div_mod (KK + 4 * A) 60 ltac:(lia)). pose proof (Z.mod_pos_bound (KK + 4 * A) 60 ltac:(lia)). lia. }
  rewrite E. generalize ((KK + 4 * A) mod 60 / 5) (k + (KK + 4 * A) / 60). intros f h. set (B := 4 * A).
  match goal with |- ?l mod 12 = ?r mod 12 => replace l with (r + (q1 + 3 * q2 - (15 * (60 * k + B) * q3 + 75 * k * e3 + 3 * (60 * k + B) * q4 + 15 * k * e4 - (60 * k + B) * q5 - 5 * k * e5) + h) * 12) by ring end.
  apply Z.mod_add. lia.
Qed.
(* the interval *)
Definition tokI (lt : list (Z * Z)) (i j : nat) : option (Z * Z) :=
  let u := Z.of_nat (j - 2) in
  match nth_error lt (j - 2) with
  | None => None
  | Some (lo, hi) =>
      let k := 4 * Z.of_nat i + 2 * u - 40 - p in
      let yh := Z.shiftl (15 * A * hi) k + 1 in
      if (8 * u + 8 <=? 4 * Z.of_nat i) && (yh <=? 2 ^ 180) then Some (2 ^ 96 - yh - 1, 2 ^ 96 - Z.shiftl (15 * A * lo) k + 1) else None
  end.
Definition Rt (t : Z) (x : option (Z * Z)) : Prop :=
  match x with None => True | Some (a, b) => a * 2 ^ EB p <= t <= b * 2 ^ EB p /\ t mod 12 = tmod end.
Lemma tokI_ok n i j : Rt (quick ka i j) (tokI (ladT n) i j).
Proof.
  unfold tokI. cbv zeta. destruct (nth_error (ladT n) (j - 2)) as [[lo hi]|] eqn:E; [|exact I].
  apply ladT_ok in E. destruct E as (L0 & L1 & L2). set (u := Z.of_nat (j - 2)) in *. assert (Hu : 0 <= u) by (unfold u; lia).
  match goal with |- Rt _ (if ?b then _ else _) => destruct b eqn:C; [|exact I] end. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1, C2.
  set (I4 := 4 * Z.of_nat i) in *. set (s := I4 - 6 - 8 * u).
  assert (Hs : exists q, 0 <= q /\ s = 4 * q + 2) by (exists (Z.of_nat i - 2 - 2 * u); unfold s, I4 in *; lia).
  set (y := A * 1021 ^ u * 2 ^ s).
  assert (EQ : quick ka i j = 2 ^ (4 * p + 9) + 3 * 2 ^ (p + 3) - (15 * y * 2 ^ (3 * p + 7) + 3 * y * 2 ^ (2 * p + 5) - y * 2 ^ (p + 2)) + (KK + y) / 5).
  { unfold quick. cbv zeta. rewrite !shift_ok, !p2_pow. reflexivity. }
  rewrite EQ. clear EQ. unfold Rt. split; [|apply tmod_ok; apply y_mod; assumption].
  assert (Hy : 0 <= y) by (unfold y; apply Z.mul_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; [exact HA|apply Z.pow_nonneg; lia]|apply Z.pow_nonneg; lia]).
  set (k := I4 + 2 * u - 40 - p) in *. set (E0 := EB p) in *.
  assert (HE : E0 = 4 * p - 87) by reflexivity.
  set (Y := 15 * y * 2 ^ (3 * p + 7)).
  assert (EY : Y * 2 ^ 128 = 15 * A * (1021 ^ u * 2 ^ 128) * 2 ^ (s + (3 * p + 7))).
  { unfold Y, y. rewrite (Z.pow_add_r 2 s (3 * p + 7)) by lia. generalize (2 ^ (3 * p + 7)) (2 ^ s) (1021 ^ u) (2 ^ 128). intros. ring. }
  assert (EK : 10 * u + (s + (3 * p + 7)) = 128 + E0 + k) by (unfold k, s; rewrite HE; ring).
  assert (PP : 0 <= 2 ^ (s + (3 * p + 7))) by (apply Z.pow_nonneg; lia).
  assert (PW : 0 < 2 ^ 128) by lia.
  assert (Bh : Y <= (Z.shiftl (15 * A * hi) k + 1) * 2 ^ E0).
  { apply (Z.mul_le_mono_pos_r _ _ (2 ^ 128) PW). rewrite EY.
    apply Z.le_trans with (15 * A * hi * 2 ^ (128 + E0 + k)).
    - rewrite <- EK, (Z.pow_add_r 2 (10 * u)) by lia.
      rewrite (assoc4 (15 * A) hi).
      apply Z.mul_le_mono_nonneg_r; [exact PP|]. apply Z.mul_le_mono_nonneg_l; [lia|exact L2].
    - assert (H0 : 0 <= hi) by (destruct (Z.le_gt_cases 0 hi) as [G|G]; [exact G|]; exfalso;
        assert (0 <= 1021 ^ u * 2 ^ 128) by (apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg; lia|lia]);
        pose proof (Z.mul_neg_pos hi (2 ^ (10 * u)) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)); lia).
      rewrite <- (Z.mul_assoc _ (2 ^ E0) (2 ^ 128)), <- (Z.pow_add_r 2 E0 128) by lia. replace (128 + E0 + k) with (E0 + 128 + k) by ring.
      apply shl_hi; [apply Z.mul_nonneg_nonneg; lia|lia|lia]. }
  assert (Bl : Z.shiftl (15 * A * lo) k * 2 ^ E0 <= Y).
  { apply (Z.mul_le_mono_pos_r _ _ (2 ^ 128) PW). rewrite EY.
    apply Z.le_trans with (15 * A * lo * 2 ^ (128 + E0 + k)).
    - rewrite <- (Z.mul_assoc _ (2 ^ E0) (2 ^ 128)), <- (Z.pow_add_r 2 E0 128) by lia. replace (128 + E0 + k) with (E0 + 128 + k) by ring.
      apply shl_lo; [apply Z.mul_nonneg_nonneg; lia|lia|lia].
    - rewrite <- EK, (Z.pow_add_r 2 (10 * u)) by lia.
      rewrite (assoc4 (15 * A) lo).
      apply Z.mul_le_mono_nonneg_r; [exact PP|]. apply Z.mul_le_mono_nonneg_l; [lia|exact L1]. }
  set (yh := Z.shiftl (15 * A * hi) k + 1) in *. set (yl := Z.shiftl (15 * A * lo) k) in *. clearbody yh yl.
  set (S := 2 ^ E0) in *. set (Q := 2 ^ (p + 2)).
  assert (HQ : 2 ^ 200 <= Q) by (unfold Q; apply Z.pow_le_mono_r; lia).
  destruct (pows p ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). change (2 ^ (4 * p - 87)) with S in E1, E5. fold Q in E2, E3, E4, E5.
  assert (S0 : 0 <= S) by (unfold S; apply Z.pow_nonneg; lia).
  assert (Y30 : Y = 30 * (y * (Q * (Q * Q)))) by (unfold Y; rewrite E3; ring).
  destruct (small_ones Q S y KK HQ E5 Hy HK) as (T1 & T2 & T3).
  { rewrite <- Y30. apply Z.le_trans with (yh * S); [exact Bh|apply Z.mul_le_mono_nonneg_r; assumption]. }
  assert (T0 : 0 <= y * Q) by (apply Z.mul_nonneg_nonneg; lia).
  fold Y. rewrite E1, E2, E4. replace (3 * y * (2 * (Q * Q))) with (6 * (y * (Q * Q))) by ring.
  clear - Bh Bl T0 T1 T2 T3 HQ. clearbody Y S Q. split; lia.
Qed.
End Tok.
