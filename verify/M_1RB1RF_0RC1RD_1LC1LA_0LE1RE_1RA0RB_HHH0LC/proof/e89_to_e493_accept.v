(* 7 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import e21_to_e196_balance e22_aend_to_aend e35_to_e702_origin e83_to_e105_model e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e89_tokj.
Import List lin3e8_arith lin3e35_kap lin3e35_hcr lin3e36_res lin3e83_law.
Local Open Scope Z_scope.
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
  set (p := pK ka). assert (Hp : 0 <= p) by (unfold p, pK; lia).
  set (u := uK ka). rewrite !p2_pow.
  assert (PW : forall x a b c, 0 <= a -> 0 <= b -> 0 <= c -> x = a * p + b * e + c -> 2 ^ x = (2 ^ p) ^ a * (2 ^ e) ^ b * 2 ^ c).
  { intros x a b c Ha Hb Hc ->. rewrite <- !Z.pow_mul_r, <- !Z.pow_add_r by lia. f_equal. ring. }
  rewrite (PW (4 * p + 9) 4 0 9), (PW (p + 3) 1 0 3), (PW (e + 8 - 6 - 8 * 0) 0 1 2), (PW (3 * p + 7) 3 0 7), (PW (2 * p + 5) 2 0 5),
    (PW (p + 2) 1 0 2), (PW (3 * p + 9 + e) 3 1 9), (PW (2 * p + 7 + e) 2 1 7), (PW (2 * p + 9) 2 0 9), (PW (p + 4 + e) 1 1 4),
    (PW (p + 4) 1 0 4), (PW (e + 2) 0 1 2), (PW (p + 5 + (e + 8)) 1 1 13), (PW (e + 8 + 3) 0 1 11), (PW (3 * p + 9 + (e + 8)) 3 1 17),
    (PW (2 * p + 7 + (e + 8)) 2 1 15) by (clear - e p;lia).
  rewrite EA. set (A := Z.of_N (Ai i')).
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
  lia.
Qed.
Lemma Y0_pos ka m t : 0 <= t -> 0 < Y0 ka m t.
Proof.
  intro Ht. unfold Y0, cqK, uK.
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

Module lin3e92_wok.
Import List lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_wok.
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
  pose proof (lin3s7_blk.Tv_bnd (omS ka)) as H. rewrite omS_len in H. fold h in H. unfold mZ.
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
  pose proof (clK_15 ka Hk) as H. apply Z.mod_divide in H; [|lia].
  pose proof (Z.divide_trans _ _ _ mZ_S_K H) as D.
  unfold clS. fold h.
  replace (15 * (clK ka mod mZ h) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
    with ((15 * clK ka - 107 + 1010 * 4 ^ Z.of_nat ka) + (- 15 * (clK ka / mZ h)) * mZ h)%Z by lia.
  apply Z.divide_add_r; [exact D | apply Z.divide_mul_r, Z.divide_refl].
Qed.
End Kappa.
End lin3e92_wok.

Module lin3e92_crossz.
Import List Znumtheory Zpow_facts lin3b1_jump lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e35_cst lin3e83_law lin3e89_tokj lin3e92_wok.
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
  replace (2 ^ (p + 3)) with (8 * w) by (unfold w; rewrite Z.pow_add_r by lia; ring).
  replace (2 ^ (3 * p + 7)) with (128 * (w * w * w)) by (unfold w; rewrite <- !Z.pow_add_r by (clear - Hk Hp Hp0 p;lia); replace (3 * p + 7) with (p + p + p + 7) by ring; rewrite (Z.pow_add_r 2 (p + p + p) 7) by (clear - Hk Hp p;lia); ring).
  replace (2 ^ (2 * p + 5)) with (32 * (w * w)) by (unfold w; rewrite <- !Z.pow_add_r by lia; replace (2 * p + 5) with (p + p + 5) by ring; rewrite (Z.pow_add_r 2 (p + p) 5) by lia; ring).
  replace (2 ^ (p + 2)) with (4 * w) by (unfold w; rewrite Z.pow_add_r by lia; ring).
  replace (Z.of_nat P) with (2 * p + 2) by (unfold p, pK, PK; lia).
  assert (W2 : w * 1 <= w * w) by (apply Z.mul_le_mono_nonneg_l; lia).
  set (B := 15 * (128 * (w * w * w)) + 3 * (32 * (w * w)) - 4 * w).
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
  assert (HY : Yq ka i j <= 2 ^ (2 * Z.of_nat ka + 16 + 10 * n + e)).
  { unfold Yq. rewrite p2_pow. fold n e.
    assert (H1 : cqK ka <= 2 ^ (2 * Z.of_nat ka + 5)).
    { unfold cqK, uK. change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. rewrite Z.pow_add_r by lia.
      assert (64 <= 2 ^ (2 * Z.of_nat ka)) by (change 64 with (2 ^ 6); apply pow2_le; lia). change (2 ^ 5) with 32. lia. }
    assert (H2 : 1021 ^ n <= 2 ^ (10 * n)).
    { rewrite Z.pow_mul_r by lia. change (2 ^ 10) with 1024. apply Z.pow_le_mono_l. lia. }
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
  assert (W4 : w * w * w * 1 <= w * w * w * w) by (apply Z.mul_le_mono_nonneg_l; (first [clear - E4 Hcap He Hj Hk Hp Hw1 e n p w; lia | clear - Hw1 w; lia | lia])).
  set (B := 15 * (4194304 * (w * w * w)) + 3 * (32768 * (w * w)) - 128 * w).
  assert (HB0 : 0 <= B) by (unfold B; (clear - E4 Hcap He Hj Hk Hp W2 e n p w; lia)).
  assert (HYB : Y * B <= w * B) by (apply Z.mul_le_mono_nonneg_r; lia).
  (clear - B Ez HY0 HYB Hcap He Hj Hk Hp Hu0 W4 Y e n p w; lia).
Qed.
End K.
End lin3e92_crossz.

Module lin3e493_head.
Import lin3s7_blk lin3r20_jumpc lin3e485_slack.
Local Open Scope bool_scope.
Definition coeff (j:nat) := 8235072*1021^N.of_nat (j-2).
Definition target j d := coeff j + 20*4^N.of_nat d.
Definition safe_top p := exists x y w,p=x::y::w /\ tdg x<=2 /\ tdg y<=2.
Definition prefix_ok j d q p :=
 (7<=q<=11)%nat /\ length p=(d+q-2)%nat /\ NF p /\ safe_top p /\ loss p<=64 /\
 exists c, 15*Tv p+32+c*4^N.of_nat (S (length p))=target j d.
Definition top_b p := match p with
 | x::y::_ => (tdg x<=?2) && (tdg y<=?2)
 | _ => false end.
Definition try_width j d q :=
 let n:=(d+q-2)%nat in let v:=(target j d-32)/15 in
 let M:=4^N.of_nat (S n) in let p:=lowW v n in
 top_b p && (loss p<=?64) && (15*Tv p+32+15*(v/M)*M =? target j d).
Lemma try_sound j d q : (7<=q<=11)%nat -> try_width j d q=true ->
 exists p,prefix_ok j d q p.
Proof.
 intros Q T. unfold try_width in T. cbv zeta in T.
 set (n:=(d+q-2)%nat) in *. set (v:=(target j d-32)/15) in *.
 set (p:=lowW v n) in *. assert (L:length p=n) by apply lowW_length.
 exists p. rewrite !andb_true_iff,N.leb_le,N.eqb_eq in T. destruct T as ((A & B) & C).
 unfold prefix_ok. split;[exact Q|]. split;[exact L|]. split;[apply NF_lowW|].
 split.
 - destruct p as [|x [|y w]];try discriminate. exists x,y,w. split;[reflexivity|].
   unfold top_b in A. rewrite andb_true_iff,!N.leb_le in A. exact A.
 - split;[exact B|]. rewrite L. eexists. exact C.
Qed.
Definition cut j := (5*j+2)%nat.
Definition bottom j := lowW ((target j (cut j)-32)/15) (cut j).
Definition base_test j :=
 (loss (bottom j)<=?64) && (15*Tv (bottom j)+32 =? target j (cut j)).
Definition small_test j :=
 base_test j && forallb (fun d=>existsb (try_width j d) (seq 7 5)) (seq 0 (cut j)).
End lin3e493_head.

Module lin3e493_slack.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e485_slack lin3e35_wok lin3e493_head.
Lemma prefix_slack p t l s : NF p -> safe_top p -> loss p<=s -> okS t=Some(l,s) ->
 exists l' s', okS (p++t)=Some(l',s') /\ LpN (length (p++t)-1)<=s'+1.
Proof.
 intros F (x & y & w & -> & X & Y) V T.
 set (v:=y::w) in *. clearbody v.
 inversion F as [|? ? H U];subst.
 assert (M:loss v<=s) by (destruct x;cbn [loss] in V;lia).
 destruct (keep_slack _ U t l s T M) as (b & a & R & _).
 pose proof (okS_len _ _ _ R) as Len.
 cbn [app length]. replace (S (length (v++t))-1)%nat with (length (v++t)) by lia.
 destruct x;try discriminate;try (exfalso;cbn [tdg] in X;lia).
 all: cbn [okS];rewrite R;eexists _,_;split;[reflexivity|lia].
Qed.
Lemma enough_alt t l s m : okS t=Some(l,s) -> (3<=m)%nat ->
 exists a b, okS (altT t m)=Some(a,b) /\ 64<=b.
Proof.
 intros T M. destruct m as [|[|[|m]]];try lia.
 destruct (okS_alt _ _ _ T m) as (v & E & V).
 pose proof (LpN_pos (length (altT t m))).
 cbn [altT okS]. rewrite E. eexists _,_. split;[reflexivity|lia].
Qed.
Definition body p m t := p ++ altT t m.
Definition digit p m := body p m [pB;pD].
Lemma plen j d q p m t : prefix_ok j d q p ->
 length (body p m t)=(d+q-2+(2*m+length t))%nat.
Proof. intros (_ & L & _). unfold body. rewrite length_app,L,altT_len. reflexivity. Qed.
Lemma accept_body j d q p m t l s :
 prefix_ok j d q p -> (3<=m)%nat -> okS t=Some(l,s) ->
 exists a b, okS (body p m t)=Some(a,b) /\ LpN (length (body p m t)-1)<=b+1.
Proof.
 intros (_ & _ & F & G & U & _) M T.
 destruct (enough_alt _ _ _ m T M) as (x & y & A & B).
 exact (prefix_slack p (altT t m) x y F G ltac:(lia) A).
Qed.
End lin3e493_slack.

Module lin3e493_tail.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e485_slack lin3e493_head.
Lemma supported j : (2<=j<=9)%nat -> small_test j=true.
Proof.
 intro J. assert (A:forallb small_test (seq 2 8)=true) by ((lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end)).
 rewrite forallb_forall in A. apply A. apply in_seq. lia.
Qed.
Lemma extend_head j n : base_test j=true ->
 let p:=repeat pC n++bottom j in
 length p=(n+cut j)%nat /\ NF p /\ loss p<=64 /\ 15*Tv p+32=target j (n+cut j).
Proof.
 intro B. unfold base_test in B. rewrite andb_true_iff,N.leb_le,N.eqb_eq in B.
 induction n as [|n IH].
 - split;[apply lowW_length|]. split;[apply NF_lowW|exact B].
 - cbv zeta in IH |- *. destruct IH as (L & F & U & E).
   change (repeat pC (S n)++bottom j) with (pC::(repeat pC n++bottom j)).
   split;[cbn [length];lia|]. split;[constructor;[reflexivity|exact F]|].
   split;[exact U|]. cbn [Tv tdg]. rewrite L.
   change (S n+cut j)%nat with (S (n+cut j)). unfold target in *.
   rewrite Nat2N.inj_succ,N.pow_succ_r'. lia.
Qed.
Theorem widths j d : small_test j=true -> exists q p,prefix_ok j d q p.
Proof.
 intro A. unfold small_test in A. rewrite andb_true_iff,forallb_forall in A.
 destruct A as [B T]. destruct (lt_dec d (cut j)) as [D|D].
 - specialize (T d ltac:(apply in_seq;lia)). apply existsb_exists in T.
   destruct T as (q & Q & V). apply in_seq in Q. exists q. apply try_sound;[lia|exact V].
 - set (n:=(d-cut j)%nat). replace d with (n+cut j)%nat by (unfold n;lia).
   destruct (extend_head j n B) as (L & F & U & E).
   set (p:=repeat pC n++bottom j) in *.
   exists 7%nat,(repeat pD 5++p). unfold prefix_ok.
   split;[lia|]. split;[rewrite length_app,repeat_length;lia|].
   split;[apply NF_app;split;[repeat constructor|exact F]|].
   split;[eexists _,_,_;split;[reflexivity|split;vm_compute;congruence]|].
   split;[exact U|]. exists 0. cbn [Tv tdg repeat app N.mul_0_l N.add_0_l]. now rewrite N.add_0_r.
Qed.
End lin3e493_tail.

Module lin3e493_accept.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e92_crossz lin3e35_wok
 lin3e493_head lin3e493_slack.
Lemma last_word p m : lastP (digit p m)=pD.
Proof.
 unfold digit,body.
 assert (H:altT [pB;pD] m <> []) by (apply altT_ne;discriminate).
 induction p as [|x v IH].
 - cbn [app]. rewrite altT_last by discriminate. reflexivity.
 - cbn [app]. rewrite lastP_cons by (destruct v;[exact H|discriminate]). exact IH.
Qed.
Lemma out_word p m : removelast (digit p m)++[pC;pC]=body p m [pB;pC;pC].
Proof.
 unfold digit,body.
 rewrite removelast_app by (apply altT_ne;discriminate).
 rewrite <-app_assoc,altT_rl by discriminate. rewrite altT_app. reflexivity.
Qed.
Lemma prefix_space ka j d q p m t l s : prefix_ok j d q p -> (3<=m)%nat ->
 (8<=ka)%nat -> (d+2*m=ka)%nat -> (2<=length t)%nat ->
 okS t=Some(l,s) -> 4<=s ->
 exists a b, okS (body p m t)=Some(a,b) /\ N.of_nat (PK ka)<=b.
Proof.
 intros A M K E L T B. destruct (accept_body _ _ _ _ m _ _ _ A M T) as (a & b & U & W).
 exists a,b. split;[exact U|].
 rewrite (plen _ _ _ _ _ _ A) in W. pose proof (proj1 A) as Rq.
 assert (R:exists x,(d+q-2+(2*m+length t)-1=S (S (S (ka-1+x))))%nat).
 { exists (length t+q-5)%nat. lia. }
 destruct R as [x Eq]. rewrite Eq,!LpN_S in W. clear Eq.
 assert (G:LpN (ka-1)<=LpN (ka-1+x)).
 { clear W. induction x as [|x IH];[rewrite Nat.add_0_r;lia|].
   rewrite Nat.add_succ_r,LpN_S. lia. }
 unfold PK,P0K,lK. lia.
Qed.
Theorem prefix_accept ka j d q p m : prefix_ok j d q p -> (3<=m)%nat ->
 (8<=ka)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+q)%nat in
 Wok (PK ka) h ((AP (PK ka)+1-Z.of_N (Tv (digit p m))) mod mZ h)%Z=true.
Proof.
 intros A U K E h. pose proof (proj1 A) as Rq. assert (K3:(3<=ka)%nat) by lia.
 assert (L:length (digit p m)=h)
   by (unfold digit,h;rewrite (plen _ _ _ _ _ _ A);cbn [length];lia).
 assert (D:NF (digit p m)).
 { unfold digit,body. apply NF_app. split;[exact (proj1 (proj2 (proj2 A)))|].
   apply altT_NF. repeat constructor. }
 assert (M:(Z.of_N (Tv (digit p m)) mod 4=0)%Z).
 { rewrite <-N2Z.inj_0. change 4%Z with (Z.of_N 4). rewrite <-N2Z.inj_mod,Tv_mod4. reflexivity. }
 assert (R:(0<=Z.of_N (Tv (digit p m))<mZ h)%Z).
 { pose proof (lin3s7_blk.Tv_bnd (digit p m)) as T. rewrite L in T. unfold mZ.
   change 4%Z with (Z.of_N 4). rewrite <-nat_N_Z,<-N2Z.inj_pow. lia. }
 destruct (Ym_c _ _ h (APmod4 ka K3) M R) as (X & Y).
 destruct (prefix_space ka j d q p m [pB;pD] 21 7 A U K E ltac:(cbn;(clear - R h;lia)) eq_refl ltac:(clear - R h;lia)) as (a & b & AA & B).
 destruct (prefix_space ka j d q p m [pB;pC;pC] 85 32 A U K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (f & g & F & G).
 apply (Wok_word _ _ _ (digit p m) a b f g).
 - unfold h. clear - K R Rq h;lia.
 - unfold h,PK,P0K. pose proof (lK_lin ka ltac:(lia)). clear - H K R Rq h;lia.
 - exact X.
 - rewrite Y,N2Z.id. reflexivity.
 - exact D.
 - exact L.
 - apply last_word.
 - exact AA.
 - rewrite out_word. exact F.
 - clear - B;lia.
 - clear - G;lia.
Qed.
End lin3e493_accept.
