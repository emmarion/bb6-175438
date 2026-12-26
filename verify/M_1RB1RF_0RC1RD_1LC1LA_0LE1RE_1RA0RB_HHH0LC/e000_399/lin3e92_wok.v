From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_wok.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
