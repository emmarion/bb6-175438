(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d40_to_r20_jumpc e22_aend_to_aend e26_to_e485_digits e503_to_e537_digit e83_to_e89_tokj.
From L3 Require lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e92_wok.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_wok.
Local Open Scope N_scope.
Definition hS (ka : nat) : nat := if Nat.odd ka then (ka + 2)%nat else (ka + 4)%nat.
Definition omS (ka : nat) : list ps :=
  if Nat.odd ka then pD :: altT [pB; pD] (Nat.div2 ka) else pD :: lin3k_phi.pA :: altT [pB; pD] (Nat.div2 ka).
Definition clS (ka : nat) : Z := (clK ka mod mZ (hS ka))%Z.
Lemma hS_bd ka : (ka + 2 <= hS ka <= ka + 4)%nat.
Proof. unfold hS. destruct (Nat.odd ka); lia. Qed.
Lemma hS_hK ka : (hS ka <= hK ka)%nat.
Proof. unfold hS, hK. destruct (Nat.odd ka); lia. Qed.
Lemma omS_len ka : length (omS ka) = hS ka.
Proof.
  unfold omS, hS. destruct (Nat.odd ka) eqn:E; cbn [length]; rewrite altT_len; cbn [length].
  - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) by lia.
    rewrite Nat.div2_succ_double. lia.
  - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
    apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double. lia.
Qed.
Lemma omS_NF ka : NF (omS ka).
Proof. unfold omS. destruct (Nat.odd ka); repeat constructor; apply altT_NF; repeat constructor. Qed.
Lemma omS_last ka : lastP (omS ka) = pD.
Proof.
  unfold omS. destruct (Nat.odd ka); repeat (rewrite lastP_cons by (try discriminate; apply altT_ne; discriminate));
    rewrite altT_last by discriminate; reflexivity.
Qed.
Lemma omK_omS ka : omK ka = (if Nat.odd ka then [lin3k_phi.pA; pC] else [lin3k_phi.pA]) ++ omS ka.
Proof. unfold omK, omS. destruct (Nat.odd ka); reflexivity. Qed.
Lemma Tv_app u : forall v, Tv (u ++ v) = Tv u * 4 ^ N.of_nat (length v) + Tv v.
Proof.
  induction u as [|x u IH]; intro v; [cbn; lia|]. cbn [app Tv]. rewrite IH, length_app.
  replace (N.of_nat (S (length u + length v))) with (N.of_nat (S (length u)) + N.of_nat (length v)) by lia.
  rewrite N.pow_add_r. lia.
Qed.
Lemma omS_ok ka t : okS t = Some (LpN (length t), 7 + 25 * N.of_nat (length t - 2)) -> (2 <= length t)%nat -> (2 <= ka)%nat ->
  exists l s, okS (if Nat.odd ka then pD :: altT t (Nat.div2 ka) else pD :: lin3k_phi.pA :: altT t (Nat.div2 ka)) = Some (l, s) /\
              3 * LpN (S ka) <= s.
Proof.
  intros Ht Hlt Hka. destruct (okS_alt t _ _ Ht (Nat.div2 ka)) as (s0 & E0 & Hs0).
  pose proof (altT_len t (Nat.div2 ka)) as EL. set (L := LpN (length (altT t (Nat.div2 ka)))) in *.
  assert (HL : LpN (S ka) <= (if Nat.odd ka then L else 4 * L + 1)).
  { unfold L. rewrite EL. destruct (Nat.odd ka) eqn:E.
    - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) by lia.
      rewrite Nat.div2_succ_double.
      replace (2 * m + length t)%nat with ((length t - 2) + S (S (2 * m)))%nat by lia.
      generalize (length t - 2)%nat. induction n as [|n IH]; [apply N.le_refl|]. cbn [Nat.add]. rewrite (LpN_S (n + S (S (2 * m)))). lia.
    - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
      apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double.
      replace (2 * m + length t)%nat with ((length t - 2) + S (S (2 * m)))%nat by lia.
      generalize (length t - 2)%nat. induction n as [|n IH]; [cbn [Nat.add]; rewrite !LpN_S; lia|].
      cbn [Nat.add]. rewrite (LpN_S (n + S (S (2 * m)))). lia. }
  pose proof (LpN_pos (S ka)) as Hp.
  destruct (Nat.odd ka).
  - pose proof (okS_D _ _ _ E0) as E1. eexists _, _. split; [exact E1|]. lia.
  - pose proof (okS_A _ _ _ E0 ltac:(lia)) as E1. pose proof (okS_D _ _ _ E1) as E2.
    eexists _, _. split; [exact E2|]. lia.
Qed.
Lemma pow_div92 b x y : (0 <= x <= y)%Z -> (b ^ x | b ^ y)%Z.
Proof. intro H. exists (b ^ (y - x))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let h := hS ka.
Lemma mZ_S_K : (mZ h | mZ (hK ka))%Z.
Proof. unfold mZ. apply pow_div92. pose proof (hS_hK ka) as H. fold h in H. lia. Qed.
Lemma YS_lt : (0 <= Z.of_N (Tv (omS ka)) < mZ h)%Z.
Proof.
  pose proof (Tv_ub (omS ka)) as H. rewrite omS_len in H. fold h in H. unfold mZ.
  apply N2Z.inj_le in H. rewrite N2Z.inj_add, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 4) with 4%Z in H. lia.
Qed.
Lemma mod_mod_div a m n : (0 < n)%Z -> (n | m)%Z -> ((a mod m) mod n = a mod n)%Z.
Proof.
  intros Hn [q Hq]. destruct (Z.eq_dec m 0) as [E|E]; [subst m; rewrite E, Zmod_0_r; reflexivity|].
  rewrite (Z.div_mod a m E) at 2. rewrite Hq at 2.
  replace (q * n * (a / m) + a mod m)%Z with (a mod m + (q * (a / m)) * n)%Z by ring. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma clS_Y : ((AP P + 1 - Z.of_N (Tv (omS ka))) mod mZ h = clS ka)%Z.
Proof.
  unfold clS, clK. fold P h. pose proof (mZ_pos h) as Hm.
  rewrite (mod_mod_div _ _ _ Hm mZ_S_K).
  rewrite omK_omS, Tv_app, omS_len. fold h.
  rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 4) with 4%Z.
  assert (E : (4 ^ Z.of_nat h | mZ h * 1)%Z -> True) by auto.
  set (T := Z.of_N (Tv (if Nat.odd ka then [lin3k_phi.pA; pC] else [lin3k_phi.pA]))).
  assert (ET : exists q, (T * 4 ^ Z.of_nat h = q * mZ h)%Z).
  { unfold T. destruct (Nat.odd ka); cbn [Tv tdg length]; rewrite mZ_4.
    - exists 13%Z. change (Z.of_N (3 * 4 ^ N.of_nat 2 + (1 * 4 ^ N.of_nat 1 + 0))) with 52%Z. ring.
    - exists 3%Z. change (Z.of_N (3 * 4 ^ N.of_nat 1 + 0)) with 12%Z. ring. }
  destruct ET as [q Eq]. rewrite Eq.
  replace (AP P + 1 - (q * mZ h + Z.of_N (Tv (omS ka))))%Z with (AP P + 1 - Z.of_N (Tv (omS ka)) + (- q) * mZ h)%Z by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma clS_m4 : (clS ka mod 4 = 1)%Z.
Proof.
  rewrite <- clS_Y.
  refine (proj1 (Ym_c (AP P) (Z.of_N (Tv (omS ka))) h (APmod4 ka Hk) _ YS_lt)).
  pose proof (Tv_mod4 (omS ka)) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_mod in H. exact H.
Qed.
Theorem wokS_K : Wok P h (clS ka) = true.
Proof.
  pose proof (omS_ok ka [pB; pD] eq_refl ltac:(cbn; lia) ltac:(lia)) as (l1 & s1 & E1 & Hs1).
  pose proof (omS_ok ka [pB; pC; pC] eq_refl ltac:(cbn; lia) ltac:(lia)) as (l2 & s2 & E2 & Hs2).
  fold (omS ka) in E1.
  assert (EP : N.of_nat P = 46 * lK ka + 10) by (unfold P, PK, P0K; lia).
  assert (HS : N.of_nat (P - h) <= 3 * LpN (S ka)).
  { unfold lK in EP. replace (S ka) with (S (S (ka - 1))) by lia. rewrite !LpN_S. lia. }
  pose proof (hS_bd ka) as Hh. fold h in Hh.
  apply (Wok_word P h (clS ka) (omS ka) l1 s1 l2 s2).
  - lia.
  - pose proof (LpN_lin (ka - 1)) as Hl. unfold lK in EP. lia.
  - exact clS_m4.
  - pose proof (Tv_mod4 (omS ka)) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_mod in H.
    rewrite <- clS_Y. rewrite (proj2 (Ym_c (AP P) (Z.of_N (Tv (omS ka))) h (APmod4 ka Hk) H YS_lt)). apply N2Z.id.
  - apply omS_NF.
  - apply omS_len.
  - apply omS_last.
  - exact E1.
  - rewrite <- E2. f_equal. unfold omS. destruct (Nat.odd ka).
    + assert (Hne : altT [pB; pD] (Nat.div2 ka) <> []) by (apply altT_ne; discriminate).
      destruct (altT [pB; pD] (Nat.div2 ka)) as [|x v] eqn:E; [contradiction|].
      change (removelast (pD :: x :: v)) with (pD :: removelast (x :: v)).
      rewrite <- E, altT_rl by discriminate. cbn [app]. rewrite altT_app. reflexivity.
    + assert (Hne : altT [pB; pD] (Nat.div2 ka) <> []) by (apply altT_ne; discriminate).
      destruct (altT [pB; pD] (Nat.div2 ka)) as [|x v] eqn:E; [contradiction|].
      change (removelast (pD :: lin3k_phi.pA :: x :: v)) with (pD :: lin3k_phi.pA :: removelast (x :: v)).
      rewrite <- E, altT_rl by discriminate. cbn [app]. rewrite altT_app. reflexivity.
  - lia.
  - lia.
Qed.
Theorem clS_15 : (mZ h | 15 * clS ka - 107 + 1010 * 4 ^ Z.of_nat ka)%Z.
Proof.
  pose proof (mZ_pos h) as Hm. pose proof (mZ_pos (hK ka)) as HmK.
  pose proof (clK_15 ka Hk) as H. apply Z.mod_divide in H; [|lia].
  pose proof (Z.divide_trans _ _ _ mZ_S_K H) as D.
  unfold clS. fold h. pose proof (Z.div_mod (clK ka) (mZ h) ltac:(lia)) as E.
  replace (15 * (clK ka mod mZ h) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
    with ((15 * clK ka - 107 + 1010 * 4 ^ Z.of_nat ka) + (- 15 * (clK ka / mZ h)) * mZ h)%Z by lia.
  apply Z.divide_add_r; [exact D | apply Z.divide_mul_r, Z.divide_refl].
Qed.
End Kappa.
End lin3e92_wok.

Module lin3e92_crossz.
Import Znumtheory Zpow_facts lin3b1_jump lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e35_cst lin3e83_law lin3e89_tokj lin3e92_wok.
Local Open Scope Z_scope.
Definition capK (ka : nat) : Z := p2 (4 * pK ka + 7) + 27.
Definition valOK (ka i j : nat) : Prop := 2 * Z.of_nat (hS ka) + 2 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Lemma mZ_2 h : mZ h = 2 ^ (2 * Z.of_nat h + 2).
Proof.
  unfold mZ. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. f_equal. lia.
Qed.
Lemma mZ_div2 h e : 2 * Z.of_nat h + 2 <= e -> (mZ h | 2 ^ e).
Proof.
  intro H. rewrite mZ_2. exists (2 ^ (e - (2 * Z.of_nat h + 2))). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma mZ_rp5 h : rel_prime (mZ h) 5.
Proof. unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r; [lia|]. apply Zgcd_1_rel_prime. reflexivity. Qed.
Lemma mZ_rp3 h : rel_prime (mZ h) 3.
Proof. unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r; [lia|]. apply Zgcd_1_rel_prime. reflexivity. Qed.
Lemma pK_l ka : pK ka = 23 * Z.of_N (lK ka) + 4.
Proof. unfold pK, P0K. lia. Qed.
Lemma lK_lin ka : (1 <= ka)%nat -> 4 * Z.of_nat ka - 3 <= Z.of_N (lK ka).
Proof. intro H. unfold lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma uK_l ka : (1 <= ka)%nat -> uK ka = 3 * Z.of_N (lK ka) + 1.
Proof. intro H. unfold uK. apply lK_Z. exact H. Qed.
Lemma pK_big ka : (1 <= ka)%nat -> 92 * Z.of_nat ka - 65 <= pK ka.
Proof. intro H. rewrite pK_l. pose proof (lK_lin ka H). lia. Qed.
Lemma Yq_form ka i j : (2 <= j)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  exists z, Yq ka i j = 5 * z + 2 /\ 0 <= z.
Proof.
  intros Hj He. set (t := Z.of_nat i - 2 - 2 * Z.of_nat (j - 2)).
  assert (Ht : 0 <= t) by (unfold t; lia).
  rewrite (Yq_Y0 ka i j t Hj Ht) by (unfold t; lia).
  destruct (mod5_ex _ _ (Y0_mod ka (j - 2) t Ht)) as [z Ez]. pose proof (Y0_pos ka (j - 2) t Ht). exists z. split; [exact Ez | lia].
Qed.
Lemma tokJ_5 ka i j z : Yq ka i j = 5 * z + 2 ->
  tokJ ka i j = p2 (4 * pK ka + 9) + 3 * p2 (pK ka + 3) - (5 * z + 2) * Bq ka + (64 * uK ka + 21 + z).
Proof.
  intro E. unfold tokJ. cbv zeta. rewrite E.
  replace (320 * uK ka + 103 + (5 * z + 2)) with ((64 * uK ka + 21 + z) * 5) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.
Lemma Yq_div ka i j : valOK ka i j -> (mZ (hS ka) | Yq ka i j).
Proof.
  intro H. unfold Yq. rewrite p2_pow. apply Z.divide_mul_r. apply mZ_div2. exact H.
Qed.
Theorem tok_res ka i j : (3 <= ka)%nat -> (2 <= j)%nat -> valOK ka i j ->
  (mZ (hS ka) | tokJ ka i j - (KRv ka + 6 - 3 * clS ka)).
Proof.
  intros Hk Hj Hv. pose proof (hS_bd ka) as Hh. pose proof (pK_big ka ltac:(lia)) as Hp.
  destruct (Yq_form ka i j Hj ltac:(unfold valOK in Hv; lia)) as (z & Ez & _).
  apply (Gauss _ 5); [|apply mZ_rp5].
  replace (5 * (tokJ ka i j - (KRv ka + 6 - 3 * clS ka)))
    with (15 * 2 ^ (pK ka + 3) + (- (5 * Bq ka - 1)) * Yq ka i j + (15 * clS ka - 107 + 1010 * 4 ^ Z.of_nat ka)).
  2:{ rewrite (tokJ_5 ka i j z Ez), Ez. unfold KRv. rewrite !p2_pow. fold (uK ka). rewrite (pK_l ka), (uK_l ka ltac:(lia)). ring. }
  apply Z.divide_add_r; [apply Z.divide_add_r|].
  - apply Z.divide_mul_r. apply mZ_div2. lia.
  - apply Z.divide_mul_r. apply Yq_div. exact Hv.
  - apply clS_15. exact Hk.
Qed.
Lemma clS_rng ka : clS ka mod mZ (hS ka) = clS ka.
Proof. unfold clS. apply Z.mod_mod. pose proof (mZ_pos (hS ka)). lia. Qed.
Lemma div_mod_eq M x c : 0 < M -> (M | x - c) -> c mod M = c -> x mod M = c.
Proof.
  intros HM [q Hq] Hc. replace x with (c + q * M) by lia. rewrite Z.mod_add by lia. exact Hc.
Qed.
Theorem rem_res ka i j K r : (3 <= ka)%nat -> (2 <= j)%nat -> valOK ka i j -> K = KRv ka ->
  K + 6 - 3 * r = tokJ ka i j -> r mod mZ (hS ka) = clS ka.
Proof.
  intros Hk Hj Hv EK E. pose proof (tok_res ka i j Hk Hj Hv) as D.
  apply div_mod_eq; [apply mZ_pos| |apply clS_rng].
  apply (Gauss _ 3); [|apply mZ_rp3].
  replace (3 * (r - clS ka)) with (- (tokJ ka i j - (KRv ka + 6 - 3 * clS ka))) by lia.
  apply Z.divide_opp_r. exact D.
Qed.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Local Notation P := (PK ka).
Lemma KRv_eq : KR P = KRv ka.
Proof.
  rewrite (KR_K ka Hk). unfold KRv. rewrite p2_pow.
  pose proof (pow_L P) as E. replace (Z.of_nat (2 * P + 3)) with (4 * pK ka + 7) in E by (unfold PK, pK; lia).
  replace (4 * pK ka + 9) with (4 * pK ka + 7 + 2) by ring. rewrite Z.pow_add_r by (unfold pK; lia). rewrite E.
  change (2 ^ 2) with 4. unfold PK, pK. lia.
Qed.
Lemma capK_L : capK ka = 6 * Z.of_N (LpN P) + 29.
Proof.
  unfold capK. rewrite p2_pow. pose proof (pow_L P) as E.
  replace (Z.of_nat (2 * P + 3)) with (4 * pK ka + 7) in E by (unfold PK, pK; lia). lia.
Qed.
Lemma tok_ub i j : (2 <= j)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  tokJ ka i j <= KRv ka - 27 * Z.of_nat P - 321.
Proof.
  intros Hj He. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz).
  rewrite (tokJ_5 ka i j z Ez). unfold KRv, Bq. cbv zeta. rewrite !p2_pow.
  set (p := pK ka). pose proof (pK_big ka ltac:(lia)) as Hp. fold p in Hp.
  assert (Hp0 : 0 <= p) by lia.
  set (w := 2 ^ p).
  assert (Hw : p < w) by (apply Z.pow_gt_lin_r; lia).
  assert (Hu : uK ka <= p) by (rewrite (uK_l ka ltac:(clear - Hk;lia)); unfold p; rewrite pK_l; (clear;lia)).
  assert (Hu0 : 0 <= uK ka) by (rewrite (uK_l ka ltac:(lia)); lia).
  replace (2 ^ (p + 3)) with (8 * w) by (unfold w; rewrite Z.pow_add_r by lia; ring).
  replace (2 ^ (3 * p + 7)) with (128 * (w * w * w)) by (unfold w; rewrite <- !Z.pow_add_r by (clear - Hk Hp Hp0 p;lia); replace (3 * p + 7) with (p + p + p + 7) by ring; rewrite (Z.pow_add_r 2 (p + p + p) 7) by (clear - Hk Hp p;lia); ring).
  replace (2 ^ (2 * p + 5)) with (32 * (w * w)) by (unfold w; rewrite <- !Z.pow_add_r by lia; replace (2 * p + 5) with (p + p + 5) by ring; rewrite (Z.pow_add_r 2 (p + p) 5) by lia; ring).
  replace (2 ^ (p + 2)) with (4 * w) by (unfold w; rewrite Z.pow_add_r by lia; ring).
  replace (Z.of_nat P) with (2 * p + 2) by (unfold p, pK, PK; lia).
  assert (W1 : 1 <= w) by lia.
  assert (W2 : w * 1 <= w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (W3 : w * w * 1 <= w * w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  set (B := 15 * (128 * (w * w * w)) + 3 * (32 * (w * w)) - 4 * w).
  assert (HB : 1920 * w <= B - 1) by (unfold B; lia).
  assert (HzB : (5 * z + 2) * 1 <= (5 * z + 2) * (B - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (H2B : 2 * (B - 1) <= (5 * z + 2) * (B - 1)) by (apply Z.mul_le_mono_nonneg_r; lia).
  replace ((5 * z + 2) * B) with ((5 * z + 2) * (B - 1) + (5 * z + 2)) by ring. lia.
Qed.
Theorem rem_range r t : KR P + 6 - 3 * r = t -> capK ka <= t -> t <= KRv ka - 27 * Z.of_nat P - 321 -> RangeZ P r.
Proof.
  intros E Hc Hu. rewrite capK_L in Hc. rewrite <- KRv_eq in Hu. pose proof (KR_K ka Hk) as EK. pose proof (AP_K ka Hk) as EA.
  unfold RangeZ, RloN. rewrite EA.
  assert (E4 : 2 * 4 ^ Z.of_nat (S P) = 6 * Z.of_N (LpN P) + 2).
  { rewrite <- pow_L. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia.
    replace (Z.of_nat (2 * P + 3)) with (1 + 2 * Z.of_nat (S P)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  rewrite E4. lia.
Qed.
Lemma capK_big : 4098 <= capK ka.
Proof.
  unfold capK. rewrite p2_pow. pose proof (pK_big ka ltac:(lia)) as Hp.
  assert (2 ^ 12 <= 2 ^ (4 * pK ka + 7)) by (apply Z.pow_le_mono_r; lia). change (2 ^ 12) with 4096 in *. lia.
Qed.
Lemma tok_prev i j : (2 <= j)%nat -> (2 * j <= i)%nat -> tokJ ka i j <= tokJ ka (i - 2) j.
Proof.
  intros Hj Hi. pose proof (tokJ_step ka i j Hj Hi). pose proof (tokJ_dec ka i j Hj Hi). lia.
Qed.
Lemma valOK_anti i j j' : (j <= j')%nat -> valOK ka i j' -> valOK ka i j.
Proof. unfold valOK. lia. Qed.
Lemma valOK_i i j : (2 <= j)%nat -> valOK ka i j -> (2 * j + 1 <= i)%nat.
Proof. unfold valOK. pose proof (hS_bd ka). lia. Qed.
Lemma land_tok i j r : (2 <= j)%nat -> valOK ka i j -> capK ka <= tokJ ka i j -> KR P + 6 - 3 * r = tokJ ka i j ->
  0 <= r /\ LandP P (Z.to_N r).
Proof.
  intros Hj Hv Hc E.
  assert (HR : RangeZ P r).
  { apply (rem_range r _ E Hc). apply tok_ub; [exact Hj|]. unfold valOK in Hv. lia. }
  assert (H0 : 0 <= r) by (destruct HR as [A _]; lia).
  split; [exact H0|].
  apply (Wok_land P (hS ka) (clS ka)); [apply wokS_K; exact Hk | | rewrite Z2N.id by exact H0; exact HR].
  rewrite Z2N.id by exact H0. apply (rem_res ka i j (KR P) r Hk Hj Hv KRv_eq E).
Qed.
Definition LandT (i j : nat) : Prop := forall r, KR P + 6 - 3 * r = tokJ ka i j -> 0 <= r /\ LandP P (Z.to_N r).
Theorem land_reg i j : (2 <= j)%nat -> valOK ka i j -> capK ka <= tokJ ka i j -> LandT i j.
Proof. intros Hj Hv Hc r E. exact (land_tok i j r Hj Hv Hc E). Qed.
Theorem crossZ_gen i : forall m j (Xs : list N) (Xl : N) r, (2 <= j)%nat -> (2 * (j + m) <= i + 2)%nat ->
  map Z.of_N Xs = map (tokJ ka (i - 2)) (seq j m) -> (4098 <= Xl)%N ->
  (forall j', (j <= j' < j + m)%nat -> 4098 <= tokJ ka (i - 2) j') ->
  KR P + 6 - 3 * r = tokJ ka i j ->
  (forall j', (j <= j' <= j + m)%nat -> LandT i j') ->
  CrossZ P r (map (fun X => (X - 2)%N) (Xs ++ [Xl])).
Proof.
  induction m as [|m IH]; intros j Xs Xl r Hj Hi EX HXl HG Er HLd.
  - destruct Xs; [|discriminate]. cbn [app map CrossZ].
    destruct (HLd j ltac:(lia) r Er) as [H0 HL]. split; [exact H0|]. split; [exact HL|]. split; [lia | exact I].
  - destruct Xs as [|X Xs]; [discriminate|]. cbn [seq map] in EX. injection EX as EX1 EX2.
    destruct (HLd j ltac:(lia) r Er) as [H0 HL]. pose proof (HG j ltac:(lia)) as Hg.
    cbn [app map CrossZ]. split; [exact H0|]. split; [exact HL|]. split; [lia|].
    apply (IH (S j) Xs Xl); [lia | lia | exact EX2 | exact HXl | intros j' Hj'; apply HG; lia | | intros j' Hj'; apply HLd; lia].
    rewrite (tokJ_step ka i j Hj ltac:(lia)), <- Er, <- EX1. unfold gz. lia.
Qed.
Theorem crossZ_last i : forall m j (Xs : list N) (Xl : N) r, (2 <= j)%nat ->
  map Z.of_N Xs = map (tokJ ka (i - 2)) (seq j m) -> (4098 <= Xl)%N ->
  KR P + 6 - 3 * r = tokJ ka i j ->
  valOK ka i (j + m) -> capK ka <= tokJ ka i (j + m) ->
  CrossZ P r (map (fun X => (X - 2)%N) (Xs ++ [Xl])).
Proof.
  intros m j Xs Xl r Hj EX HXl Er Hv Hc.
  pose proof (valOK_i i (j + m) ltac:(lia) Hv) as Hi. pose proof capK_big as Hcb.
  assert (Hcj : forall j', (j <= j' <= j + m)%nat -> capK ka <= tokJ ka i j').
  { intros j' Hj'. pose proof (tokJ_anti ka i j' (j + m) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  apply (crossZ_gen i m j Xs Xl r Hj ltac:(lia) EX HXl); [ | exact Er | ].
  - intros j' Hj'. pose proof (tok_prev i j' ltac:(lia) ltac:(lia)). pose proof (Hcj j' ltac:(lia)). lia.
  - intros j' Hj'. apply land_reg; [lia | apply (valOK_anti i j' (j + m)); [lia | exact Hv] | apply Hcj; lia].
Qed.
Theorem crossZ_reg i m (Xs : list N) r :
  map Z.of_N Xs = map (tokJ ka (i - 2)) (seq 2 m) ->
  KR P + 6 - 3 * r = tokJ ka i 2 ->
  ((1 <= m)%nat -> valOK ka i (m + 1) /\ capK ka <= tokJ ka i (m + 1)) ->
  CrossZ P r (map (fun X => (X - 2)%N) Xs).
Proof.
  intros EX Er H. destruct m as [|m]; [destruct Xs; [exact I | discriminate]|].
  destruct (H ltac:(lia)) as [Hv Hc].
  assert (Hne : Xs <> []) by (intro E0; subst; discriminate).
  destruct (exists_last Hne) as (Xs0 & Xl & ->).
  rewrite seq_S, !map_app in EX. cbn [map] in EX. apply app_inj_tail in EX as [EX0 EXl].
  pose proof (valOK_i i (S m + 1) ltac:(lia) Hv) as Hi.
  pose proof (tok_prev i (2 + m) ltac:(clear;lia) ltac:(clear - Hi;lia)) as Hpv. pose proof capK_big as Hcb.
  replace (S m + 1)%nat with (2 + m)%nat in * by lia.
  apply (crossZ_last i m 2 Xs0 Xl r (le_n 2) EX0 ltac:(lia) Er Hv Hc).
Qed.
Lemma pow2_le a b : 0 <= a -> a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.
Lemma cap_exp i j : (2 <= j)%nat -> 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2) ->
  4 * Z.of_nat i + 2 * Z.of_nat j + 2 * Z.of_nat ka + 15 <= pK ka -> capK ka <= tokJ ka i j.
Proof.
  intros Hj He Hcap. destruct (Yq_form ka i j Hj He) as (z & Ez & Hz).
  rewrite (tokJ_5 ka i j z Ez). rewrite <- Ez. unfold capK, Bq. cbv zeta.
  set (p := pK ka) in *. pose proof (pK_big ka ltac:(lia)) as Hp. fold p in Hp.
  set (e := 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2)) in *.
  set (n := Z.of_nat (j - 2)).
  assert (Hn : 0 <= n) by (unfold n; lia).
  assert (HY : Yq ka i j <= 2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e)).
  { unfold Yq. rewrite p2_pow. fold n e.
    assert (H1 : cqK ka <= 2 ^ (2 * Z.of_nat ka + 5)).
    { unfold cqK, uK. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. rewrite Z.pow_add_r by lia.
      assert (64 <= 2 ^ (2 * Z.of_nat ka)) by (change 64 with (2 ^ 6); apply pow2_le; lia). change (2 ^ 5) with 32. lia. }
    assert (H2 : 1021 ^ n <= 2 ^ (10 * n)).
    { rewrite Z.pow_mul_r by lia. change (2 ^ 10) with 1024. apply Z.pow_le_mono_l. lia. }
    assert (H3 : 0 < 2 ^ e) by (apply Z.pow_pos_nonneg; lia).
    assert (H4 : 0 < 1021 ^ n) by (apply Z.pow_pos_nonneg; lia).
    assert (H5 : 0 < cqK ka) by (unfold cqK, uK; assert (0 < 4 ^ Z.of_nat ka) by (apply Z.pow_pos_nonneg; lia); lia).
    replace (2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e)) with (2 ^ 11 * 2 ^ (2 * Z.of_nat ka + 5) * 2 ^ (10 * n) * 2 ^ e)
      by (rewrite <- !Z.pow_add_r by (first [clear - He Hk e n; lia | clear; lia | clear - Hk; lia | clear - Hk n; lia | clear - He e; lia | lia]); f_equal; ring).
    apply Z.mul_le_mono_nonneg_r; [lia|].
    apply Z.mul_le_mono_nonneg; [| |lia|exact H2].
    - apply Z.mul_nonneg_nonneg; lia.
    - apply Z.mul_le_mono_nonneg; [lia | change (2 ^ 11) with 2048; lia | lia | exact H1]. }
  assert (HY2 : 2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e) <= 2 ^ (p - 5)).
  { apply pow2_le; [(clear - He Hk e n; lia)|]. unfold e, n in *. lia. }
  rewrite !p2_pow.
  set (w := 2 ^ (p - 5)) in *.
  assert (Hw1 : 1 <= w) by (unfold w; change 1 with (2 ^ 0); apply pow2_le; lia).
  assert (PW : forall c, 0 <= c -> 2 ^ (p + c) = 2 ^ (c + 5) * w).
  { intros c Hc. unfold w. rewrite <- Z.pow_add_r by lia. f_equal. ring. }
  assert (E1 : 2 ^ (4 * p + 9) = 2 ^ 29 * (w * w * w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by (clear - Hk Hp p;lia). f_equal. ring. }
  assert (E2 : 2 ^ (4 * p + 7) = 2 ^ 27 * (w * w * w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by (first [clear - Hk Hp p; lia | clear; lia | lia]). f_equal. ring. }
  assert (E3 : 2 ^ (3 * p + 7) = 2 ^ 22 * (w * w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by (first [clear - Hcap He Hj Hk Hp e p; lia | clear; lia | lia]). f_equal. ring. }
  assert (E4 : 2 ^ (2 * p + 5) = 2 ^ 15 * (w * w)).
  { unfold w. rewrite <- !Z.pow_add_r by (first [clear - Hcap He Hj Hk Hp e p; lia | clear; lia | lia]). f_equal. ring. }
  rewrite E1, E2, E3, E4, (PW 3), (PW 2) by (clear;lia).
  set (Y := Yq ka i j) in *. assert (HYw : Y <= w) by (clear - HY HY2 Hcap He Hj Hk Hp Y e n p w; lia). assert (HY0 : 0 <= Y) by (clear - Ez Hcap He Hj Hk Hp Hz Y e n p; lia).
  assert (Hu0 : 0 <= uK ka) by (rewrite (uK_l ka ltac:(lia)); (clear - Hcap He Hj Hk Hp e n p; lia)).
  change (2 ^ 29) with 536870912. change (2 ^ 27) with 134217728. change (2 ^ 22) with 4194304. change (2 ^ 15) with 32768.
  change (2 ^ (3 + 5)) with 256. change (2 ^ (2 + 5)) with 128.
  assert (W2 : w * 1 <= w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (W3 : w * w * 1 <= w * w * w) by (apply Z.mul_le_mono_nonneg_l; (first [clear - E4 Hcap He Hj Hk Hp Hw1 e n p w; lia | clear - E4 Hcap He Hj Hk Hp e n p w; lia | clear - Hw1 w; lia | lia])).
  assert (W4 : w * w * w * 1 <= w * w * w * w) by (apply Z.mul_le_mono_nonneg_l; (first [clear - E4 Hcap He Hj Hk Hp Hw1 e n p w; lia | clear - Hw1 w; lia | lia])).
  set (B := 15 * (4194304 * (w * w * w)) + 3 * (32768 * (w * w)) - 128 * w).
  assert (HB0 : 0 <= B) by (unfold B; (clear - E4 Hcap He Hj Hk Hp W2 e n p w; lia)).
  assert (HYB : Y * B <= w * B) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (EwB : w * B = 62914560 * (w * w * w * w) + 98304 * (w * w * w) - 128 * (w * w)) by (unfold B; ring).
  (clear - B Ez HY0 HYB Hcap He Hj Hk Hp Hu0 W4 Y e n p w; lia).
Qed.
End K.
End lin3e92_crossz.

Module lin3e508_dist.
Import lin3e35_hcr lin3e503_price lin3e93_sweep.
Definition distance (y:N) w := p4 w-Z.of_N y mod p4 w.
Lemma quad_pos w : 0<p4 w.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma quad_step w : p4 (S w)=4*p4 w.
Proof. rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma quad_plus a b : p4 (a+b)=p4 a*p4 b.
Proof. rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma quad_le a b : (a<=b)%nat -> p4 a<=p4 b.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma dist_step y w : distance y (S w)=distance y w+(3-Z.of_N (part y w))*p4 w.
Proof.
 unfold distance,part. rewrite N2Z.inj_mod,N2Z.inj_div,N2Z.inj_pow,nat_N_Z.
 change (Z.of_N 4) with 4. rewrite <-p4_eq,quad_step,(Z.mul_comm 4).
 rewrite Z.rem_mul_r by (pose proof (quad_pos w);lia). ring.
Qed.
Lemma dist_le y a b : (a<=b)%nat -> distance y a<=distance y b.
Proof.
 intro H. induction H as [|b H IH];[lia|].
 rewrite dist_step. assert (L:(part y b<4)%N) by (unfold part;apply N.mod_lt;lia).
 pose proof (quad_pos b). nia.
Qed.
Lemma credit_dist y b s i :
 distance y (S (b+i))-distance y (S b)-4*Z.of_nat i <= 3*(funds y b s i-s).
Proof.
 induction i as [|i IH];[rewrite Nat.add_0_r;cbn [funds];lia|].
 cbn [funds]. rewrite Nat.add_succ_r,dist_step.
 pose proof (pow4_L (b+i)) as V. rewrite <-p4_eq in V.
 set (d:=part y (S (b+i))) in *.
 assert (L:(d<4)%N) by (unfold d,part;apply N.mod_lt;lia).
 unfold delta. destruct (N.leb_spec 2 d);nia.
Qed.
Lemma dist_lower y i e :
 (e<=2+i)%nat -> 7+4*Z.of_nat i<=distance y e -> 0<=funds y 1 3 i.
Proof.
 intros E X. pose proof (dist_le y e (S (1+i)) E).
 pose proof (credit_dist y 1 3 i).
 assert (B:distance y 2<=16) by (unfold distance;change (p4 2) with 16;pose proof (Z.mod_pos_bound (Z.of_N y) 16 ltac:(lia));lia).
 lia.
Qed.
End lin3e508_dist.

Module lin3e508_size.
Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e83_law lin3e92_crossz lin3e93_sweep.
Definition factorY m j := 1479*1021^Z.of_nat (j-2)*p4 (2*m+5).
Lemma splitY ka i m j : (2<=j)%nat -> (i=m+2*j)%nat ->
 Yq ka i j=(87+30*p4 ka)*factorY m j.
Proof.
 intros J I. unfold Yq,cqK,lin3e83_law.uK,factorY.
 rewrite p2_pow,!p4_eq.
 replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2*Z.of_nat (2*m+5)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4. ring.
Qed.
Lemma factor_size m j : (2<=j<=m)%nat ->
 1<=factorY m j /\ 65536*factorY m j<=p4 (8*m+12).
Proof.
 intro J. unfold factorY.
 pose proof (Z.pow_pos_nonneg 1021 (Z.of_nat (j-2)) ltac:(lia) ltac:(lia)).
 pose proof (quad_pos (2*m+5)).
 split;[nia|].
 assert (B:1021^Z.of_nat (j-2)<=p4 (5*(j-2))).
 { rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia. }
 apply Z.le_trans with (p4 (14+5*(j-2)+(2*m+5))).
 - rewrite (quad_plus (14+5*(j-2))), (quad_plus 14). change (p4 14) with 268435456. nia.
 - apply quad_le. lia.
Qed.
Lemma factor_fits ka m j : (2<=j<=m)%nat ->
 let x:=factorY m j in let a:=87*x-32 in let b:=30*x+320 in
 let r:=(8*m+12)%nat in
 0<=a /\ 2*a<=p4 r /\ 0<=a+p4 ka*b /\ 2*(a+p4 ka*b)<=p4 (ka+r).
Proof.
 intros J x a b r. destruct (factor_size _ _ J) as [A B]. fold x r in A,B.
 pose proof (quad_pos ka). rewrite quad_plus. unfold a,b. repeat split;nia.
Qed.
Lemma shift_bound m : (8<=m)%nat -> 240*Z.of_nat (8*m+12)<=p4 (2*m).
Proof.
 intro M. induction M as [|m M IH].
 - change (p4 (2*8)) with 4294967296. lia.
 - replace (2*S m)%nat with (S (S (2*m))) by lia. rewrite !quad_step. lia.
Qed.
Lemma full_bound ka r : (1<=ka)%nat -> (6<=r)%nat ->
 120*Z.of_nat (2+(PK ka-1))<=p4 (ka+r).
Proof.
 intros K R. rewrite quad_plus. pose proof (quad_le 6 r R) as H. change (p4 6) with 4096 in H.
 pose proof (quad_pos ka). pose proof (pK_l ka).
 pose proof (lK_Z ka K) as E. rewrite <-p4_eq in E.
 unfold PK,pK in *. nia.
Qed.
End lin3e508_size.

Module lin3e510_size.
Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e508_size lin3e93_sweep.
Definition smallA m j := 275+1021*1025*87*factorY m j.
Definition smallB m j := 1600+1021*1025*30*factorY m j.
Definition widthR m := (8*m+24)%nat.
Definition childN ka := 92*((p4 ka-1)/3)+24.
Lemma room_t m : (18<=m)%nat -> 240*Z.of_nat (widthR m)<=p4 m.
Proof.
 intro M. unfold widthR. induction M;[change (p4 18) with 68719476736;lia|rewrite quad_step;lia].
Qed.
Lemma room_a m j : (2<=j<=m)%nat ->
 275<=smallA m j /\ 32*smallA m j<=p4 (widthR m) /\
 3200<=smallB m j /\ 32*smallB m j<=p4 (widthR m).
Proof.
 intro J. destruct (factor_size m j J) as [F B].
 unfold widthR,smallA,smallB. replace (8*m+24)%nat with (8*m+12+12)%nat by lia.
 rewrite (quad_plus (8*m+12)). change (p4 12) with 16777216. lia.
Qed.
Lemma amount_child ka m j : (1<=ka)%nat -> (2<=j<=m)%nat ->
 exists y:N, 15*Z.of_N y=smallA m j+p4 ka*smallB m j /\
 4*childN ka+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+widthR m).
Proof.
 intros K J.
 pose proof (lK_Z ka K) as R. rewrite <-p4_eq in R.
 set (f:=factorY m j).
 assert (F:(3|f)).
 { exists (493*1021^Z.of_nat (j-2)*p4 (2*m+5)). unfold f,factorY. ring. }
 destruct F as [u E].
 set (y:=125+320*Z.of_N (lK ka)+1021*205*87*u+1021*205*10*f*p4 ka).
 assert (A:15*y=smallA m j+p4 ka*smallB m j).
 { unfold smallA,smallB. fold f. unfold y. rewrite E. ring_simplify. lia. }
 destruct (room_a m j J) as (L & B & D & H).
 pose proof (quad_pos ka).
 assert (P:4*childN ka+7<=y).
 { unfold childN. replace ((p4 ka-1)/3) with (Z.of_N (lK ka))
    by (apply (Z.div_unique _ _ _ 0);lia). nia. }
 exists (Z.to_N y). rewrite Z2N.id by nia. rewrite (quad_plus ka). repeat split;nia.
Qed.
Lemma early_a m j : exists z,smallA m j=275+p4 m*z.
Proof.
 exists (1021*1025*87*(1479*1021^Z.of_nat (j-2))*p4 (m+5)).
 unfold smallA,factorY. replace (2*m+5)%nat with (m+(m+5))%nat by lia.
 rewrite (quad_plus m). ring.
Qed.
End lin3e510_size.

Module lin3e509_factor.
Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e508_size lin3e93_sweep.
Lemma factor_five m j : factorY m j mod 5=1.
Proof.
 unfold factorY. replace (2*m+5)%nat with (2*m+4+1)%nat by lia.
 rewrite quad_plus. change (p4 1) with 4.
 replace (2*m+4)%nat with (2*(m+2))%nat by lia.
 rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia.
 change (4^Z.of_nat 2) with 16.
 rewrite (Z.mul_mod (1479*_) _ 5), (Z.mul_mod 1479 _ 5), (Z.mul_mod (16^_) 4 5) by lia.
 assert (A:forall x n:Z, x mod 5=1 -> 0<=n -> x^n mod 5=1).
 { intros x n X N. pattern n. apply natlike_ind;[reflexivity| |exact N].
   intros a H I. rewrite Z.pow_succ_r by lia. rewrite Z.mul_mod by lia. rewrite X,I. reflexivity. }
 rewrite (A 1021 (Z.of_nat (j-2)) eq_refl ltac:(lia)), (A 16 (Z.of_nat (m+2)) eq_refl ltac:(lia)). reflexivity.
Qed.
Lemma whole_amount ka m j : (1<=ka)%nat -> (2<=j<=m)%nat ->
 let f:=factorY m j in let w:=(ka+(8*m+12))%nat in
 exists x:N, 15*Z.of_N x=87*f-32+p4 ka*(30*f+320) /\ 4*Z.of_N x+28<p4 w.
Proof.
 intros K J f w.
 pose proof (factor_five m j) as V. fold f in V. rewrite Z.mod_eq in V by lia.
 pose proof (lK_Z ka K) as E. rewrite <-p4_eq in E.
 set (x:=29*(f/5)+25+64*Z.of_N (lK ka)+2*p4 ka*f).
 assert (L:15*x=87*f-32+p4 ka*(30*f+320)) by (unfold x;ring_simplify;lia).
 pose proof (factor_fits ka m j J) as (_ & _ & A & B).
 fold f w in A,B. exists (Z.to_N x). rewrite Z2N.id by lia.
 pose proof (quad_le 6 w ltac:(unfold w;lia)) as D. change (p4 6) with 4096 in D. lia.
Qed.
End lin3e509_factor.
