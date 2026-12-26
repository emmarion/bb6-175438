From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e19_head lin3e19_can lin3e19_cert lin3e21_pass lin3e22_climb lin3e35_wok lin3e35_mwin.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint alt (x y : ps) (t : list ps) (m : nat) : list ps := match m with O => t | S m' => x :: y :: alt x y t m' end.
Lemma alt_len x y t : forall m, length (alt x y t m) = (2 * m + length t)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [alt length]. rewrite IH. lia. Qed.
Lemma alt_NF x y t : nfz x = true -> nfz y = true -> NF t -> forall m, NF (alt x y t m).
Proof. intros Hx Hy Ht. induction m as [|m IH]; [exact Ht|]. cbn [alt]. repeat constructor; assumption. Qed.
Lemma alt_Tv x y t : forall m,
  15 * Tv (alt x y t m) + (4 * tdg x + tdg y) * p4 (S (length t)) = 15 * Tv t + (4 * tdg x + tdg y) * p4 (S (2 * m + length t)).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [alt Tv length]. rewrite alt_len.
  replace (N.of_nat (S (S (2 * m + length t)))) with (N.succ (N.of_nat (S (2 * m + length t)))) by lia.
  replace (N.of_nat (S (2 * S m + length t))) with (N.succ (N.succ (N.of_nat (S (2 * m + length t))))) by lia.
  rewrite !N.pow_succ_r'. revert IH. generalize (4 ^ N.of_nat (S (2 * m + length t))), (Tv (alt x y t m)), (4 ^ N.of_nat (S (length t))), (Tv t).
  intros a b c d IH. lia.
Qed.
Lemma okS_B v l s : okS v = Some (l, s) -> okS (pB :: v) = Some (4 * l + 1, s + l - 1).
Proof. intro H. cbn [okS]. rewrite H. reflexivity. Qed.
Lemma okS_altCD t l s : okS t = Some (l, s) -> forall m, exists s', okS (alt pC pD t m) = Some (LpN (length (alt pC pD t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [alt]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [alt okS length]. rewrite E. eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma okS_altAC t l s : okS t = Some (l, s) -> forall m, exists s', okS (alt lin3k_phi.pA pC t m) = Some (LpN (length (alt lin3k_phi.pA pC t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [alt]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [alt length]. pose proof (LpN_pos (length (alt lin3k_phi.pA pC t m))) as Hp.
    pose proof (okS_C _ _ _ E) as E1. pose proof (okS_A _ _ _ E1 ltac:(lia)) as E2. rewrite E2.
    eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma rpf_altCD f t : forall m, rpf f 1 (alt pC pD t m) = alt lin3k_phi.pA pC (rpf f 1 t) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [alt rpf phi_ plo mk]. rewrite IH. reflexivity. Qed.
Lemma Tv_top x v : (Tv (x :: v) / p4 (length (x :: v))) mod 4 = tdg x.
Proof.
  cbn [Tv length]. pose proof (Tv_ub v) as B. pose proof (p4_pos (S (length v))) as Hp.
  set (q := p4 (S (length v))) in *.
  replace (tdg x * q + Tv v) with (Tv v + tdg x * q) by lia.
  rewrite N.div_add by lia. rewrite (N.div_small (Tv v) q) by lia. rewrite N.add_0_l.
  apply N.mod_small. destruct x; cbn; lia.
Qed.
Lemma Tv_lt w : Tv w < p4 (S (length w)).
Proof. pose proof (Tv_ub w). lia. Qed.
Lemma passB_word P j w : NF w -> length w = j -> (1 <= j)%nat -> (j <= P)%nat -> 4 * N.of_nat (S P) + 7 <= p4 j ->
  tdg (hd pD w) <> 3 -> okb w = true -> w0okB (WRof w) = true -> passB P j (Tv w) = true.
Proof.
  intros Hn Hl H1 H2 H3 Ht Ho Hw. unfold passB. rewrite Tv_mod4. subst j. rewrite (lowW_Tv w Hn), Ho, Hw.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (N.leb_le _ _) H3).
  destruct w as [|x v]; [cbn in H1; lia|]. rewrite Tv_top. cbn [hd] in Ht.
  rewrite (proj2 (N.eqb_neq _ _) Ht). reflexivity.
Qed.
Lemma winB_word n k0 j w we : NF w -> length w = j -> (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat ->
  8 * N.of_nat n + 7 <= p4 k0 -> tdg (hd pD w) <> 3 -> okb w = true -> w0okB (W0of w) = true ->
  NF we -> length we = j -> (p4 (S j) - (2 * Tv w) mod p4 (S j)) mod p4 (S j) = Tv we -> tdg (hd pD we) <> 3 -> okb we = true ->
  winB n k0 j (Tv w) = true.
Proof.
  intros Hn Hl H1 H2 H3 H4 Ht Ho Hw Hne Hle He Hte Hoe. unfold winB. cbv zeta. rewrite He, Tv_mod4.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Nat.leb_le _ _) H3), (proj2 (N.leb_le _ _) H4).
  assert (Hj : (1 <= j)%nat) by lia. subst j.
  replace (lowW (Tv we) (length w)) with we by (rewrite <- Hle; symmetry; apply lowW_Tv; exact Hne).
  rewrite (lowW_Tv w Hn), Ho, Hw, Hoe.
  destruct w as [|x v]; [cbn in Hj; lia|]. destruct we as [|xe ve]; [cbn in Hle; lia|].
  rewrite Tv_top. rewrite <- Hle, Tv_top. cbn [hd] in Ht, Hte.
  rewrite (proj2 (N.eqb_neq _ _) Ht), (proj2 (N.eqb_neq _ _) Hte). reflexivity.
Qed.
Definition wYK (od : bool) (p : nat) : list ps := (if od then [pB; pB] else [pC; lin3k_phi.pA; pD]) ++ alt pC pD [] p.
Definition wRK (od : bool) (p : nat) : list ps := (if od then [pB] else [pD; pC]) ++ alt lin3k_phi.pA pC [pB] p.
Definition wEK (od : bool) (p : nat) : list ps := (if od then [pB] else [pD; pC]) ++ alt lin3k_phi.pA pC [lin3k_phi.pA; pB; pD] (p - 1).
Definition jW (od : bool) (p : nat) : nat := if od then (2 * p + 2)%nat else (2 * p + 3)%nat.
Lemma wY_len od p : length (wYK od p) = jW od p.
Proof. unfold wYK, jW. rewrite length_app, alt_len. destruct od; cbn [length]; lia. Qed.
Lemma wE_len od p : (1 <= p)%nat -> length (wEK od p) = jW od p.
Proof. intro H. unfold wEK, jW. rewrite length_app, alt_len. destruct od; cbn [length]; lia. Qed.
Lemma wY_NF od p : NF (wYK od p).
Proof. unfold wYK. apply NF_app. split; [destruct od; repeat constructor|]. apply alt_NF; try reflexivity. constructor. Qed.
Lemma wE_NF od p : NF (wEK od p).
Proof. unfold wEK. apply NF_app. split; [destruct od; repeat constructor|]. apply alt_NF; try reflexivity. repeat constructor. Qed.
Lemma wY_hd od p : tdg (hd pD (wYK od p)) <> 3.
Proof. destruct od; cbn; lia. Qed.
Lemma wE_hd od p : tdg (hd pD (wEK od p)) <> 3.
Proof. destruct od; cbn; lia. Qed.
Lemma wY_ok od p : okb (wYK od p) = true.
Proof.
  destruct (okS_altCD [] 1 0 eq_refl p) as (s & E & _). unfold wYK. destruct od; cbn [app].
  - exact (okS_okb _ _ _ (okS_B _ _ _ (okS_B _ _ _ E))).
  - pose proof (LpN_pos (length (alt pC pD [] p))).
    exact (okS_okb _ _ _ (okS_C _ _ _ (okS_A _ _ _ (okS_D _ _ _ E) ltac:(lia)))).
Qed.
Lemma wR_ok od p : okb (wRK od p) = true.
Proof.
  destruct (okS_altAC [pB] 5 0 eq_refl p) as (s & E & _). unfold wRK. destruct od; cbn [app].
  - exact (okS_okb _ _ _ (okS_B _ _ _ E)).
  - exact (okS_okb _ _ _ (okS_D _ _ _ (okS_C _ _ _ E))).
Qed.
Lemma wE_ok od p : okb (wEK od p) = true.
Proof.
  destruct (okS_altAC [lin3k_phi.pA; pB; pD] 85 6 eq_refl (p - 1)) as (s & E & _). unfold wEK. destruct od; cbn [app].
  - exact (okS_okb _ _ _ (okS_B _ _ _ E)).
  - exact (okS_okb _ _ _ (okS_D _ _ _ (okS_C _ _ _ E))).
Qed.
Lemma wY_WR od p : WRof (wYK od p) = wRK od p.
Proof. unfold wYK, wRK, WRof. destruct od; cbn [app rpf phi_ plo mk]; rewrite rpf_altCD; reflexivity. Qed.
Lemma wY_W0 od p : W0of (wYK od p) = wRK od p.
Proof. unfold wYK, wRK, W0of. destruct od; cbn [app rpf phi_ plo mk]; rewrite rpf_altCD; reflexivity. Qed.
Lemma wR_w0 od p : w0okB (wRK od p) = true.
Proof. pose proof (wR_ok od p) as H. unfold wRK in *. destruct od; cbn [app w0okB isAb negb andb] in *; exact H. Qed.
Lemma wY_Tv od p : 15 * Tv (wYK od p) + 16 = (if od then 616 else 1696) * p4 (2 * p).
Proof.
  unfold wYK. rewrite Tv_app, alt_len. cbn [length]. rewrite Nat.add_0_r.
  pose proof (alt_Tv pC pD [] p) as T. cbn [Tv tdg length] in T. rewrite Nat.add_0_r in T.
  replace (N.of_nat (S (2 * p))) with (N.succ (N.of_nat (2 * p))) in T by lia. rewrite N.pow_succ_r' in T.
  change (4 ^ N.of_nat 1) with 4 in T.
  revert T. generalize (Tv (alt pC pD [] p)), (p4 (2 * p)). intros a v T. destruct od; cbn [Tv tdg length]; change (4 ^ N.of_nat 3) with 64;
    change (4 ^ N.of_nat 2) with 16; change (4 ^ N.of_nat 1) with 4; lia.
Qed.
Lemma wE_Tv od p : (1 <= p)%nat -> 15 * Tv (wEK od p) = (if od then 688 else 448) * p4 (2 * p) + 32.
Proof.
  intro Hp. unfold wEK. rewrite Tv_app, alt_len. cbn [length].
  pose proof (alt_Tv lin3k_phi.pA pC [lin3k_phi.pA; pB; pD] (p - 1)) as T. cbn [Tv tdg length] in T.
  replace (2 * (p - 1) + 3)%nat with (S (2 * p)) in * by lia.
  replace (N.of_nat (S (S (2 * p)))) with (N.succ (N.succ (N.of_nat (2 * p)))) in T by lia.
  replace (N.of_nat (S (2 * p))) with (N.succ (N.of_nat (2 * p))) by lia. rewrite !N.pow_succ_r' in *.
  change (4 ^ N.of_nat 4) with 256 in T. change (4 ^ N.of_nat 3) with 64 in T. change (4 ^ N.of_nat 2) with 16 in T.
  change (4 ^ N.of_nat 1) with 4 in T.
  revert T. generalize (Tv (alt lin3k_phi.pA pC [lin3k_phi.pA; pB; pD] (p - 1))), (p4 (2 * p)). intros a v T.
  destruct od; cbn [Tv tdg length]; change (4 ^ N.of_nat 2) with 16; change (4 ^ N.of_nat 1) with 4; lia.
Qed.
Lemma jW_M od p : p4 (S (jW od p)) = (if od then 64 else 256) * p4 (2 * p).
Proof.
  unfold jW. destruct od.
  - replace (N.of_nat (S (2 * p + 2))) with (N.succ (N.succ (N.succ (N.of_nat (2 * p))))) by lia. rewrite !N.pow_succ_r'. lia.
  - replace (N.of_nat (S (2 * p + 3))) with (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * p)))))) by lia. rewrite !N.pow_succ_r'. lia.
Qed.
Lemma wE_neg od p : (1 <= p)%nat ->
  (p4 (S (jW od p)) - (2 * Tv (wYK od p)) mod p4 (S (jW od p))) mod p4 (S (jW od p)) = Tv (wEK od p).
Proof.
  intro Hp. pose proof (wY_Tv od p) as TY. pose proof (wE_Tv od p Hp) as TE. rewrite jW_M.
  assert (Hv : 16 <= p4 (2 * p)).
  { replace (2 * p)%nat with (2 + (2 * p - 2))%nat by lia. rewrite p4_add. change (p4 2) with 16.
    pose proof (p4_pos (2 * p - 2)). lia. }
  revert TY TE Hv. generalize (Tv (wYK od p)), (Tv (wEK od p)), (p4 (2 * p)). intros y e v TY TE Hv.
  destruct od.
  - assert (E1 : (2 * y) mod (64 * v) = 2 * y - 64 * v).
    { symmetry. apply (N.mod_unique _ _ 1); lia. }
    rewrite E1. replace (64 * v - (2 * y - 64 * v)) with e by lia. apply N.mod_small. lia.
  - assert (E1 : (2 * y) mod (256 * v) = 2 * y) by (apply N.mod_small; lia).
    rewrite E1. replace (256 * v - 2 * y) with e by lia. apply N.mod_small. lia.
Qed.
Theorem pass_wY od p P : (1 <= p)%nat -> (jW od p <= P)%nat -> 4 * N.of_nat (S P) + 7 <= p4 (jW od p) ->
  passB P (jW od p) (Tv (wYK od p)) = true.
Proof.
  intros Hp H1 H2. apply passB_word; try assumption.
  - apply wY_NF. - apply wY_len. - unfold jW; destruct od; lia. - apply wY_hd. - apply wY_ok.
  - rewrite wY_WR. apply wR_w0.
Qed.
Theorem win_wY od p n k0 : (1 <= p)%nat -> (1 <= k0)%nat -> (k0 <= jW od p)%nat -> (2 * k0 + jW od p + 2 <= n)%nat ->
  8 * N.of_nat n + 7 <= p4 k0 -> winB n k0 (jW od p) (Tv (wYK od p)) = true.
Proof.
  intros Hp H1 H2 H3 H4. apply (winB_word n k0 _ _ (wEK od p)); try assumption.
  - apply wY_NF. - apply wY_len. - apply wY_hd. - apply wY_ok. - rewrite wY_W0. apply wR_w0.
  - apply wE_NF. - apply wE_len; exact Hp. - apply wE_neg; exact Hp. - apply wE_hd. - apply wE_ok.
Qed.
