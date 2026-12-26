From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_cst lin3e35_hcr.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint altT (t : list ps) (m : nat) : list ps := match m with O => t | S m' => pB :: pD :: altT t m' end.
Lemma altT_len t : forall m, length (altT t m) = (2 * m + length t)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [altT length]. rewrite IH. lia. Qed.
Lemma altT_ne t m : t <> [] -> altT t m <> [].
Proof. destruct m; [auto|discriminate]. Qed.
Lemma altT_rl t : t <> [] -> forall m, removelast (altT t m) = altT (removelast t) m.
Proof.
  intros Ht. induction m as [|m IH]; [reflexivity|]. cbn [altT].
  pose proof (altT_ne t m Ht) as Hne. destruct (altT t m) as [|x v] eqn:E; [contradiction|].
  cbn [removelast]. cbn [removelast] in IH. rewrite <- IH. reflexivity.
Qed.
Lemma altT_app t v : forall m, altT t m ++ v = altT (t ++ v) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [altT app]. rewrite IH. reflexivity. Qed.
Lemma altT_NF t : NF t -> forall m, NF (altT t m).
Proof. intros Ht. induction m as [|m IH]; [exact Ht|]. cbn [altT]. repeat constructor. exact IH. Qed.
Lemma altT_last t : t <> [] -> forall m, lastP (altT t m) = lastP t.
Proof.
  intros Ht. induction m as [|m IH]; [reflexivity|]. cbn [altT].
  rewrite lastP_cons by discriminate. rewrite lastP_cons by (apply altT_ne; exact Ht). exact IH.
Qed.
Lemma altT_Tv t : forall m, 15 * Tv (altT t m) + 32 * 4 ^ N.of_nat (length t) = 15 * Tv t + 32 * 4 ^ N.of_nat (2 * m + length t).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [altT Tv tdg length]. rewrite altT_len.
  replace (N.of_nat (S (S (2 * m + length t)))) with (N.succ (N.succ (N.of_nat (2 * m + length t)))) by lia.
  replace (N.of_nat (2 * S m + length t)) with (N.succ (N.succ (N.of_nat (2 * m + length t)))) by lia.
  rewrite !N.pow_succ_r'. lia.
Qed.
Lemma okS_len : forall w l s, okS w = Some (l, s) -> l = LpN (length w).
Proof.
  induction w as [|x w IH]; intros l s H; [cbn in H; injection H as <- _; reflexivity|].
  cbn [okS] in H. destruct (okS w) as [[l0 s0]|]; [|discriminate]. specialize (IH l0 s0 eq_refl). subst l0.
  cbn [length]. rewrite LpN_S.
  destruct x; try (destruct w; [|discriminate]); try (destruct (1 <=? s0)); try discriminate; injection H as <- _; reflexivity.
Qed.
Lemma okS_alt t l s : okS t = Some (l, s) -> forall m, exists s', okS (altT t m) = Some (LpN (length (altT t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [altT]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [altT okS length]. rewrite E. eexists. split; [rewrite !LpN_S; reflexivity|]. pose proof (LpN_pos (length (altT t m))). lia.
Qed.
Lemma Tv_ub w : Tv w + 4 <= 4 ^ N.of_nat (S (length w)).
Proof.
  induction w as [|x w IH]; [cbn; lia|]. cbn [Tv length].
  replace (N.of_nat (S (S (length w)))) with (N.succ (N.of_nat (S (length w)))) by lia. rewrite N.pow_succ_r'.
  assert (tdg x <= 3) by (destruct x; cbn; lia). nia.
Qed.
Lemma Wok_word P h c om l1 s1 l2 s2 : (1 <= h)%nat -> (h <= P)%nat -> (c mod 4 = 1)%Z ->
  Z.to_N ((AP P - (c - c mod 4)) mod mZ h) = Tv om -> NF om -> length om = h -> lastP om = pD ->
  okS om = Some (l1, s1) -> okS (removelast om ++ [pC; pC]) = Some (l2, s2) ->
  N.of_nat (P - h) <= s1 -> N.of_nat (P - h) <= s2 -> Wok P h c = true.
Proof.
  intros H1 H2 Hc HY Hn Hl Hla E1 E2 Hs1 Hs2. unfold Wok. cbv zeta. rewrite HY, <- Hl, (lowW_Tv om Hn), Hla.
  cbn [outP]. rewrite E1, E2, Tv_mod4, Hl.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Z.eqb_eq _ _) Hc).
  rewrite (proj2 (N.leb_le _ _) Hs1), (proj2 (N.leb_le _ _) Hs2). reflexivity.
Qed.
Lemma Ym_c A Y h : (A mod 4 = 0)%Z -> (Y mod 4 = 0)%Z -> (0 <= Y < mZ h)%Z ->
  (((A + 1 - Y) mod mZ h) mod 4 = 1 /\
   (A - ((A + 1 - Y) mod mZ h - ((A + 1 - Y) mod mZ h) mod 4)) mod mZ h = Y)%Z.
Proof.
  intros HA HY Hb. pose proof (mZ_pos h) as Hm.
  assert (E4 : (((A + 1 - Y) mod mZ h) mod 4 = 1)%Z).
  { rewrite mod_mZ_4. rewrite (Z.div_mod A 4), (Z.div_mod Y 4), HA, HY by lia.
    replace (4 * (A / 4) + 0 + 1 - (4 * (Y / 4) + 0))%Z with (1 + (A / 4 - Y / 4) * 4)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  split; [exact E4|]. rewrite E4.
  replace (A - ((A + 1 - Y) mod mZ h - 1))%Z with (A + 1 - (A + 1 - Y) mod mZ h)%Z by lia.
  rewrite Zminus_mod_idemp_r. replace (A + 1 - (A + 1 - Y))%Z with Y by lia. apply Z.mod_small. exact Hb.
Qed.
Definition hK (ka : nat) : nat := if Nat.odd ka then (ka + 4)%nat else (ka + 5)%nat.
Definition omK (ka : nat) : list ps :=
  if Nat.odd ka then lin3k_phi.pA :: pC :: pD :: altT [pB; pD] (Nat.div2 ka)
  else lin3k_phi.pA :: pD :: lin3k_phi.pA :: altT [pB; pD] (Nat.div2 ka).
Definition clK (ka : nat) : Z := ((AP (PK ka) + 1 - Z.of_N (Tv (omK ka))) mod mZ (hK ka))%Z.
Lemma omK_len ka : length (omK ka) = hK ka.
Proof.
  unfold omK, hK. destruct (Nat.odd ka) eqn:E; cbn [length]; rewrite altT_len; cbn [length].
  - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) by lia.
    rewrite Nat.div2_succ_double. lia.
  - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
    apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double. lia.
Qed.
Lemma omK_NF ka : NF (omK ka).
Proof. unfold omK. destruct (Nat.odd ka); repeat constructor; apply altT_NF; repeat constructor. Qed.
Lemma omK_last ka : lastP (omK ka) = pD.
Proof.
  unfold omK. destruct (Nat.odd ka); repeat (rewrite lastP_cons by (try discriminate; apply altT_ne; discriminate));
    rewrite altT_last by discriminate; reflexivity.
Qed.
Lemma omK_Tv ka : 15 * Tv (omK ka) + 32 = (if Nat.odd ka then 12608 else 49472) * 4 ^ N.of_nat ka.
Proof.
  unfold omK. destruct (Nat.odd ka) eqn:E.
  - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) at 1 by lia.
    rewrite Nat.div2_succ_double. cbn [Tv tdg length]. rewrite altT_len. cbn [length].
    pose proof (altT_Tv [pB; pD] m) as T. cbn [Tv tdg length] in T. change (4 ^ N.of_nat 2) with 16 in T.
    change (4 ^ N.of_nat 1) with 4 in T.
    replace (N.of_nat (S (S (S (2 * m + 2))))) with (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m + 1)))))) by lia.
    replace (N.of_nat (S (S (2 * m + 2)))) with (N.succ (N.succ (N.succ (N.of_nat (2 * m + 1))))) by lia.
    replace (N.of_nat (S (2 * m + 2))) with (N.succ (N.succ (N.of_nat (2 * m + 1)))) by lia.
    replace (N.of_nat (2 * m + 2)) with (N.succ (N.of_nat (2 * m + 1))) in T by lia.
    rewrite !N.pow_succ_r' in *. lia.
  - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
    apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double. cbn [Tv tdg length]. rewrite altT_len. cbn [length].
    pose proof (altT_Tv [pB; pD] m) as T. cbn [Tv tdg length] in T. change (4 ^ N.of_nat 2) with 16 in T.
    change (4 ^ N.of_nat 1) with 4 in T.
    replace (N.of_nat (S (S (S (2 * m + 2))))) with (N.succ (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m))))))) by lia.
    replace (N.of_nat (S (S (2 * m + 2)))) with (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m)))))) by lia.
    replace (N.of_nat (S (2 * m + 2))) with (N.succ (N.succ (N.succ (N.of_nat (2 * m))))) by lia.
    replace (N.of_nat (2 * m + 2)) with (N.succ (N.succ (N.of_nat (2 * m)))) in T by lia.
    rewrite !N.pow_succ_r' in *. lia.
Qed.
Lemma okS_D v l s : okS v = Some (l, s) -> okS (pD :: v) = Some (4 * l + 1, s + 3 * l).
Proof. intro H. cbn [okS]. rewrite H. reflexivity. Qed.
Lemma okS_C v l s : okS v = Some (l, s) -> okS (pC :: v) = Some (4 * l + 1, s + 2 * l).
Proof. intro H. cbn [okS]. rewrite H. reflexivity. Qed.
Lemma okS_A v l s : okS v = Some (l, s) -> 1 <= s -> okS (lin3k_phi.pA :: v) = Some (4 * l + 1, s - 1).
Proof. intros H Hs. cbn [okS]. rewrite H. destruct (N.leb_spec 1 s); [reflexivity|lia]. Qed.
Lemma omK_ok ka t : okS t = Some (LpN (length t), 7 + 25 * N.of_nat (length t - 2)) -> (2 <= length t)%nat -> (2 <= ka)%nat ->
  exists l s, okS (if Nat.odd ka then lin3k_phi.pA :: pC :: pD :: altT t (Nat.div2 ka) else lin3k_phi.pA :: pD :: lin3k_phi.pA :: altT t (Nat.div2 ka)) = Some (l, s) /\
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
  - pose proof (okS_D _ _ _ E0) as E1. pose proof (okS_C _ _ _ E1) as E2.
    pose proof (okS_A _ _ _ E2 ltac:(lia)) as E3. eexists _, _. split; [exact E3|]. lia.
  - pose proof (okS_A _ _ _ E0 ltac:(lia)) as E1. pose proof (okS_D _ _ _ E1) as E2.
    pose proof (okS_A _ _ _ E2 ltac:(lia)) as E3. eexists _, _. split; [exact E3|]. lia.
Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let h := hK ka.
Lemma h_bd : (ka + 4 <= h <= ka + 5)%nat.
Proof. unfold h, hK. destruct (Nat.odd ka); lia. Qed.
Lemma P_l : N.of_nat P = 46 * lK ka + 10.
Proof. unfold P, PK, P0K. lia. Qed.
Lemma APmod4 : (AP P mod 4 = 0)%Z.
Proof.
  unfold P. rewrite (AP_K ka Hk). fold P. pose proof P_l as EP.
  assert (EL : exists a, LpN P = 4 * a + 1) by (destruct P as [|p] eqn:E; [lia|]; exists (LpN p); apply LpN_S).
  assert (El : exists b, lK ka = 4 * b + 1).
  { unfold lK. destruct (ka - 1)%nat as [|p] eqn:E; [lia|]. exists (LpN p). apply LpN_S. }
  destruct EL as [a Ea], El as [b Eb]. rewrite Ea.
  replace (6 * Z.of_N (4 * a + 1) - 3 * Z.of_nat P - 10)%Z with ((6 * Z.of_N a - 138 * Z.of_N b - 43) * 4)%Z by lia.
  apply Z.mod_mul. lia.
Qed.
Lemma Y_lt : (0 <= Z.of_N (Tv (omK ka)) < mZ h)%Z.
Proof.
  pose proof (Tv_ub (omK ka)) as H. rewrite omK_len in H. fold h in H. unfold mZ.
  apply N2Z.inj_le in H. rewrite N2Z.inj_add, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 4) with 4%Z in H. lia.
Qed.
Lemma clK_m4 : (clK ka mod 4 = 1)%Z.
Proof.
  refine (proj1 (Ym_c (AP P) (Z.of_N (Tv (omK ka))) h APmod4 _ Y_lt)).
  pose proof (Tv_mod4 (omK ka)) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_mod in H. exact H.
Qed.
Theorem wok_K : Wok P h (clK ka) = true.
Proof.
  pose proof (omK_ok ka [pB; pD] eq_refl ltac:(cbn; lia) ltac:(lia)) as (l1 & s1 & E1 & Hs1).
  pose proof (omK_ok ka [pB; pC; pC] eq_refl ltac:(cbn; lia) ltac:(lia)) as (l2 & s2 & E2 & Hs2).
  fold (omK ka) in E1.
  assert (HS : N.of_nat (P - h) <= 3 * LpN (S ka)).
  { pose proof P_l as EP. unfold lK in EP. replace (S ka) with (S (S (ka - 1))) by lia. rewrite !LpN_S. lia. }
  apply (Wok_word P h (clK ka) (omK ka) l1 s1 l2 s2).
  - pose proof h_bd. lia.
  - pose proof P_l as EP. pose proof (LpN_lin (ka - 1)) as Hl. unfold lK in EP. pose proof h_bd. lia.
  - exact clK_m4.
  - pose proof (Tv_mod4 (omK ka)) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_mod in H.
    unfold clK. fold P h. rewrite (proj2 (Ym_c (AP P) (Z.of_N (Tv (omK ka))) h APmod4 H Y_lt)). apply N2Z.id.
  - apply omK_NF.
  - apply omK_len.
  - apply omK_last.
  - exact E1.
  - rewrite <- E2. f_equal. unfold omK. destruct (Nat.odd ka).
    + assert (Hne : altT [pB; pD] (Nat.div2 ka) <> []) by (apply altT_ne; discriminate).
      destruct (altT [pB; pD] (Nat.div2 ka)) as [|x v] eqn:E; [contradiction|].
      change (removelast (lin3k_phi.pA :: pC :: pD :: x :: v)) with (lin3k_phi.pA :: pC :: pD :: removelast (x :: v)).
      rewrite <- E, altT_rl by discriminate. cbn [app]. rewrite altT_app. reflexivity.
    + assert (Hne : altT [pB; pD] (Nat.div2 ka) <> []) by (apply altT_ne; discriminate).
      destruct (altT [pB; pD] (Nat.div2 ka)) as [|x v] eqn:E; [contradiction|].
      change (removelast (lin3k_phi.pA :: pD :: lin3k_phi.pA :: x :: v)) with (lin3k_phi.pA :: pD :: lin3k_phi.pA :: removelast (x :: v)).
      rewrite <- E, altT_rl by discriminate. cbn [app]. rewrite altT_app. reflexivity.
  - lia.
  - lia.
Qed.
Lemma pow_divide b x y : (0 <= x <= y)%Z -> (b ^ x | b ^ y)%Z.
Proof. intro H. exists (b ^ (y - x))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma res_core : (mZ h | crK ka + 255 * (AP P + 1 - Z.of_N (Tv (omK ka))))%Z /\
                 (mZ h | 15 * (AP P + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z.
Proof.
  pose proof (omK_Tv ka) as EY. pose proof P_l as EP. pose proof (lK_Z ka ltac:(lia)) as Eu.
  pose proof (pow4_L P) as EQ. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl.
  pose proof h_bd as Hh.
  assert (EM : mZ h = (4 ^ Z.of_nat ka * (if Nat.odd ka then 1024 else 4096))%Z).
  { unfold mZ, h, hK. destruct (Nat.odd ka).
    - replace (Z.of_nat (S (ka + 4))) with (Z.of_nat ka + 5)%Z by lia. rewrite Z.pow_add_r by lia. reflexivity.
    - replace (Z.of_nat (S (ka + 5))) with (Z.of_nat ka + 6)%Z by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (D1 : (mZ h | 2 ^ Z.of_nat (PbK ka))%Z).
  { unfold mZ. change 4%Z with (2 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. apply pow_divide. unfold PbK, P0K. lia. }
  assert (D2 : (mZ h | 4 ^ Z.of_nat (S P))%Z) by (unfold mZ; apply pow_divide; lia).
  assert (EA : AP P = (6 * Z.of_N (LpN P) - 3 * Z.of_nat P - 10)%Z) by (exact (AP_K ka Hk)).
  rewrite EA. unfold crK.
  revert EY EP Eu EQ EM D1 D2. generalize (mZ h), (2 ^ Z.of_nat (PbK ka))%Z, (4 ^ Z.of_nat (S P))%Z, (Z.of_N (LpN P)).
  intros m W Q L EY EP Eu EQ EM D1 D2.
  destruct (Nat.odd ka); apply (f_equal Z.of_N) in EY; rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in EY.
  - split.
    + replace (1020 * W + 17170 * 4 ^ Z.of_nat ka - 1819 + 255 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))))%Z
        with (1020 * W + 510 * Q - 204 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_add_r; apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
    + replace (15 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
        with (30 * Q - 12 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
  - split.
    + replace (1020 * W + 17170 * 4 ^ Z.of_nat ka - 1819 + 255 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))))%Z
        with (1020 * W + 510 * Q - 204 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_add_r; apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
    + replace (15 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
        with (30 * Q - 12 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
Qed.
Theorem res_K : ((crK ka + 255 * clK ka) mod mZ h = 0)%Z.
Proof.
  unfold clK. fold P h. pose proof (mZ_pos h) as Hm.
  rewrite Zplus_mod, Zmult_mod_idemp_r, <- Zplus_mod. apply Z.mod_divide; [lia|]. exact (proj1 res_core).
Qed.
Theorem clK_15 : ((15 * clK ka - 107 + 1010 * 4 ^ Z.of_nat ka) mod mZ h = 0)%Z.
Proof.
  unfold clK. fold P h. pose proof (mZ_pos h) as Hm.
  replace (15 * ((AP P + 1 - Z.of_N (Tv (omK ka))) mod mZ h) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
    with ((- 107 + 1010 * 4 ^ Z.of_nat ka) + 15 * ((AP P + 1 - Z.of_N (Tv (omK ka))) mod mZ h))%Z by lia.
  rewrite Zplus_mod, Zmult_mod_idemp_r, <- Zplus_mod. apply Z.mod_divide; [lia|].
  replace (-107 + 1010 * 4 ^ Z.of_nat ka + 15 * (AP P + 1 - Z.of_N (Tv (omK ka))))%Z
    with (15 * (AP P + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z by lia.
  exact (proj2 res_core).
Qed.
End Kappa.
