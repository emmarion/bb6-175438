(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d40_to_r20_jumpc e19_chain_to_chain e19_to_e21_chk e22_aend_to_aend e26_to_e485_digits e27_to_e28_merge e28_to_e272_landing.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e35_mwin.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e28_crit lin3e28_merge lin3e35_kap lin3e35_cst
 lin3e35_hcr lin3e35_wok.
Lemma okW_okb w : okW w -> okb w = true.
Proof.
  induction w as [|x v IH]; intro H; [reflexivity|]. destruct H as [H1 H2]. cbn [okb]. rewrite (IH H1).
  destruct x; try reflexivity; try (subst v; reflexivity). apply N.leb_le. exact H2.
Qed.
Lemma okS_okb w l s : okS w = Some (l, s) -> okb w = true.
Proof. intro H. apply okW_okb. exact (proj1 (okS_ok w l s H)). Qed.
Definition Wd (bb : bool) (t : list ps) (mm : nat) : list ps :=
  if bb then lin3k_phi.pA :: pC :: pD :: altT t mm else lin3k_phi.pA :: pD :: lin3k_phi.pA :: altT t mm.
Lemma omK_Wd ka : omK ka = Wd (Nat.odd ka) [pB; pD] (Nat.div2 ka).
Proof. unfold omK, Wd. destruct (Nat.odd ka); reflexivity. Qed.
Lemma Wd_len bb t mm : length (Wd bb t mm) = (2 * mm + length t + 3)%nat.
Proof. unfold Wd. destruct bb; cbn [length]; rewrite altT_len; lia. Qed.
Lemma Wd_NF bb t mm : NF t -> NF (Wd bb t mm).
Proof. intro H. unfold Wd. destruct bb; repeat constructor; apply altT_NF; exact H. Qed.
Lemma Wd_Tv15 bb t mm : 15 * Tv (Wd bb t mm) + 32 * 4 ^ N.of_nat (length t) =
  15 * Tv t + (if bb then 3152 else 3092) * 4 ^ N.of_nat (2 * mm + length t).
Proof.
  pose proof (altT_Tv t mm) as E. unfold Wd. destruct bb; cbn [Tv tdg length]; rewrite altT_len;
    replace (N.of_nat (S (S (S (2 * mm + length t))))) with (N.succ (N.succ (N.succ (N.of_nat (2 * mm + length t))))) by lia;
    replace (N.of_nat (S (S (2 * mm + length t)))) with (N.succ (N.succ (N.of_nat (2 * mm + length t)))) by lia;
    replace (N.of_nat (S (2 * mm + length t))) with (N.succ (N.of_nat (2 * mm + length t))) by lia;
    rewrite !N.pow_succ_r'; lia.
Qed.
Lemma Wd_okS bb t mm l0 s0 : okS t = Some (l0, s0) -> 2 <= s0 ->
  (exists l s, okS (Wd bb t mm) = Some (l, s)) /\ (exists l s, okS (tl (Wd bb t mm)) = Some (l, s)).
Proof.
  intros Ht Hs. destruct (okS_alt t _ _ Ht mm) as (s1 & E0 & Hs1).
  pose proof (LpN_pos (length (altT t mm))) as Hp. unfold Wd. destruct bb; cbn [tl].
  - pose proof (okS_D _ _ _ E0) as E1. pose proof (okS_C _ _ _ E1) as E2. pose proof (okS_A _ _ _ E2 ltac:(lia)) as E3.
    split; eexists _, _; [exact E3|exact E2].
  - pose proof (okS_A _ _ _ E0 ltac:(lia)) as E1. pose proof (okS_D _ _ _ E1) as E2. pose proof (okS_A _ _ _ E2 ltac:(lia)) as E3.
    split; eexists _, _; [exact E3|exact E2].
Qed.
Lemma Wd_tl bb t mm v : tl (Wd bb t mm) ++ v = tl (Wd bb (t ++ v) mm).
Proof. unfold Wd. destruct bb; cbn [tl app]; rewrite altT_app; reflexivity. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let h := hK ka.
Let m := Nat.div2 ka.
Let b := Nat.odd ka.
Let v := 4 ^ N.of_nat (2 * m).
Lemma ka_m : ka = (2 * m + (if b then 1 else 0))%nat.
Proof. pose proof (Nat.div2_odd ka) as E. fold m b in E. destruct b; cbn [Nat.b2n] in E; lia. Qed.
Lemma h_m : h = (2 * m + 5)%nat.
Proof. pose proof ka_m as E. unfold h, hK. fold b. destruct b; lia. Qed.
Lemma u_v : 4 ^ N.of_nat ka = (if b then 4 else 1) * v.
Proof.
  pose proof ka_m as E. rewrite E at 1. unfold v. destruct b.
  - replace (N.of_nat (2 * m + 1)) with (N.succ (N.of_nat (2 * m))) by lia. rewrite N.pow_succ_r'. reflexivity.
  - replace (2 * m + 0)%nat with (2 * m)%nat by lia. lia.
Qed.
Lemma v_ge : 16 <= v.
Proof.
  pose proof ka_m as E. assert (Hm : (1 <= m)%nat) by (destruct b; lia). unfold v.
  replace (N.of_nat (2 * m)) with (2 + N.of_nat (2 * (m - 1))) by lia. rewrite N.pow_add_r.
  pose proof (N.pow_nonzero 4 (N.of_nat (2 * (m - 1))) ltac:(lia)). lia.
Qed.
Lemma powv e : 4 ^ N.of_nat (2 * m + e) = 4 ^ N.of_nat e * v.
Proof. unfold v. rewrite Nat2N.inj_add, N.pow_add_r. lia. Qed.
Let Y := Tv (Wd b [pB; pD] m).
Let xm := Tv (Wd b [pB; pC; pA] m).
Let T4 := Tv (Wd b [pB; pB; pD] m).
Let M := 4 ^ N.of_nat (S (S h)).
Lemma EYv : 15 * Y + 32 = (if b then 50432 else 49472) * v.
Proof.
  pose proof (Wd_Tv15 b [pB; pD] m) as E. cbn [length Tv tdg] in E. rewrite (powv 2) in E. fold Y in E.
  change (4 ^ N.of_nat 2) with 16 in E. change (4 ^ N.of_nat 1) with 4 in E. destruct b; lia.
Qed.
Lemma Exv : 15 * xm = (if b then 201728 else 197888) * v + 292.
Proof.
  pose proof (Wd_Tv15 b [pB; pC; pA] m) as E. cbn [length Tv tdg] in E. rewrite (powv 3) in E. fold xm in E.
  change (4 ^ N.of_nat 3) with 64 in E. change (4 ^ N.of_nat 2) with 16 in E. change (4 ^ N.of_nat 1) with 4 in E. destruct b; (clear - E Hk h m v xm;lia).
Qed.
Lemma ET4 : 15 * T4 = (if b then 201728 else 197888) * v + 352.
Proof.
  pose proof (Wd_Tv15 b [pB; pB; pD] m) as E. cbn [length Tv tdg] in E. rewrite (powv 3) in E. fold T4 in E.
  change (4 ^ N.of_nat 3) with 64 in E. change (4 ^ N.of_nat 2) with 16 in E. change (4 ^ N.of_nat 1) with 4 in E. destruct b; (clear - E Hk T4 h m v;lia).
Qed.
Lemma EM : M = 16384 * v.
Proof. unfold M. rewrite h_m. replace (S (S (2 * m + 5))) with (2 * m + 7)%nat by lia. rewrite powv. reflexivity. Qed.
Theorem dm_K : Z.to_N ((12 * Z.of_nat P + 16 + 4 * clK ka) mod 4 ^ Z.of_nat (S (S h))) = M - xm.
Proof.
  pose proof EYv as EY. pose proof Exv as EX. pose proof EM as EMv. pose proof v_ge as Hv.
  assert (Hxm : xm = 4 * Y + 28) by (destruct b; lia).
  assert (HxM : xm + 60 <= M) by (destruct b; lia).
  pose proof (mZ_pos h) as Hm.
  assert (EMZ : (4 ^ Z.of_nat (S (S h)) = 4 * mZ h)%Z).
  { unfold mZ. rewrite (Nat2Z.inj_succ (S h)), Z.pow_succ_r by lia. reflexivity. }
  assert (EMN : (Z.of_N M = 4 * mZ h)%Z).
  { unfold M. rewrite N2Z.inj_pow, nat_N_Z. exact EMZ. }
  unfold clK. fold P h. rewrite omK_Wd. fold b m Y. rewrite EMZ.
  rewrite <- (Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r.
  assert (D : (4 * mZ h | 8 * 4 ^ Z.of_nat (S P))%Z).
  { apply Z.divide_mul_r. rewrite <- EMZ. apply (pow_divide ka Hk). pose proof (h_bd ka Hk) as Hh. fold h in Hh.
    pose proof (P_l ka) as EP. fold P in EP. pose proof (LpN_lin (ka - 1)) as Hl. unfold lK in EP. lia. }
  destruct D as [q Eq].
  assert (EA : AP P = (6 * Z.of_N (LpN P) - 3 * Z.of_nat P - 10)%Z) by (exact (AP_K ka Hk)).
  pose proof (pow4_L P) as EQ.
  apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound; lia). rewrite N2Z.inj_sub by lia. rewrite EMN.
  symmetry. apply (Z.mod_unique _ _ (q - 1)); [left; lia|]. rewrite EA. lia.
Qed.
Theorem mwin_K : mwin true P (ka + 4) h (Z.to_N ((12 * Z.of_nat P + 16 + 4 * clK ka) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof.
  rewrite dm_K. pose proof EYv as EY. pose proof Exv as EX. pose proof ET4 as ET. pose proof EM as EMv. pose proof v_ge as Hv.
  pose proof h_m as Eh. pose proof ka_m as Eka. pose proof u_v as Eu.
  pose proof (P_l ka) as EP. fold P in EP. pose proof (lK_4 ka ltac:(lia)) as El.
  assert (HxM : xm + 60 <= M) by (destruct b; (clear - EMv EX El Eu Hv M h m v xm;lia)).
  assert (Ht4 : xm + 4 = T4) by (destruct b; (clear - ET EX T4 h m v xm;lia)).
  unfold mwin. cbv zeta. fold M.
  replace ((M + 4 - (M - xm)) mod M) with T4 by (rewrite <- Ht4; replace (M + 4 - (M - xm)) with (xm + 4) by (clear - EMv ET Hk Ht4 HxM M T4 b h m v xm;lia); symmetry; apply N.mod_small; (clear - HxM M xm;lia)).
  replace ((M - (M - xm)) mod M) with xm by (replace (M - (M - xm)) with xm by (clear - EMv ET Hk Ht4 HxM M T4 b h m v xm;lia); symmetry; apply N.mod_small; (clear - HxM M xm;lia)).
  assert (L4 : length (Wd b [pB; pB; pD] m) = S h) by (rewrite Wd_len; cbn [length]; (clear - Eh Hk h m;lia)).
  assert (L5 : length (Wd b [pB; pC; pA] m) = S h) by (rewrite Wd_len; cbn [length]; lia).
  assert (A1 : Nat.leb 2 (ka + 4) = true).
  { apply Nat.leb_le. lia. }
  assert (A2 : Nat.leb (ka + 4) h = true).
  { apply Nat.leb_le. lia. }
  assert (A3 : Nat.leb (2 * (ka + 4) + h + 2) P = true).
  { apply Nat.leb_le. unfold P, PK, P0K. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl. lia. }
  assert (A4 : (4 * N.of_nat (2 * P + 1) + 7 <=? 4 ^ N.of_nat (ka + 4)) = true).
  { apply N.leb_le. replace (N.of_nat (ka + 4)) with (N.of_nat ka + 4) by lia. rewrite N.pow_add_r. change (4 ^ 4) with 256. lia. }
  assert (A5 : ((M - xm) mod 4 =? 0) = true).
  { apply N.eqb_eq. pose proof (Tv_mod4 (Wd b [pB; pC; pA] m)) as Hx4. fold xm in Hx4.
    assert (Ex : xm = 4 * (xm / 4)) by (pose proof (N.div_mod xm 4 ltac:(clear;lia)); (clear - H Hk Hx4 h m xm;lia)).
    replace (M - xm) with ((4096 * v - xm / 4) * 4) by (clear - EMv Ex Hk Hx4 HxM M h m v xm;lia). apply N.Div0.mod_mul. }
  assert (A6 : negb (M - xm =? 0) = true).
  { apply negb_true_iff. apply N.eqb_neq. lia. }
  assert (A7 : (T4 mod 64 =? 32) = true).
  { apply N.eqb_eq. unfold T4, Wd. destruct b.
    + change (lin3k_phi.pA :: pC :: pD :: altT [pB; pB; pD] m) with ([lin3k_phi.pA; pC; pD] ++ altT [pB; pB; pD] m).
      change (altT [pB; pB; pD] m) with (altT ([] ++ [pB; pB; pD]) m).
      rewrite <- (altT_app [] [pB; pB; pD] m), app_assoc, Tv_app. cbn [length Tv tdg]. change (4 ^ N.of_nat 3) with 64.
      change (4 ^ N.of_nat 2) with 16. change (4 ^ N.of_nat 1) with 4.
      match goal with |- (?p * Tv ?w + ?c) mod 64 = 32 => replace (p * Tv w + c) with (160 + Tv w * 64) by lia end.
      rewrite N.Div0.mod_add. reflexivity.
    + change (lin3k_phi.pA :: pD :: lin3k_phi.pA :: altT [pB; pB; pD] m) with ([lin3k_phi.pA; pD; lin3k_phi.pA] ++ altT [pB; pB; pD] m).
      change (altT [pB; pB; pD] m) with (altT ([] ++ [pB; pB; pD]) m).
      rewrite <- (altT_app [] [pB; pB; pD] m), app_assoc, Tv_app. cbn [length Tv tdg]. change (4 ^ N.of_nat 3) with 64.
      change (4 ^ N.of_nat 2) with 16. change (4 ^ N.of_nat 1) with 4.
      match goal with |- (?p * Tv ?w + ?c) mod 64 = 32 => replace (p * Tv w + c) with (160 + Tv w * 64) by lia end.
      rewrite N.Div0.mod_add. reflexivity. }
  assert (C8 : crB4 (S P) (S h) T4 = true).
  { unfold crB4.
    assert (EL : lowW T4 (S h) = Wd b [pB; pB; pD] m) by (unfold T4; rewrite <- L4; apply lowW_Tv; apply Wd_NF; repeat constructor).
    rewrite EL. destruct (proj1 (Wd_okS b [pB; pB; pD] m _ _ eq_refl ltac:(lia))) as (l1 & s1 & E1).
    rewrite (okS_okb _ _ _ E1). cbn [andb]. apply N.leb_le. fold T4. change (4 ^ N.of_nat (S (S h))) with M. destruct b; lia. }
  assert (A9 : negb ((xm / 4 ^ N.of_nat h) mod 4 =? 3) = true).
  { apply negb_true_iff. apply N.eqb_neq. rewrite Eh, (powv 5). change (4 ^ N.of_nat 5) with 1024.
    assert (EQd : (if b then 13 else 12) = xm / (1024 * v)).
    { apply (N.div_unique _ _ _ (xm - (if b then 13312 else 12288) * v)); destruct b; (clear - EMv ET EX EY El Eu Ht4 Hv HxM M T4 Y h m v xm;lia). }
    rewrite <- EQd. destruct b; discriminate. }
  assert (C10 : okb (lowW (4 * xm) (h + 1)) = true).
  { destruct (proj2 (Wd_okS b [pB; pC; pA; pD] m _ _ eq_refl ltac:(lia))) as (l1 & s1 & E1).
    change [pB; pC; pA; pD] with ([pB; pC; pA] ++ [pD]) in E1. rewrite <- Wd_tl in E1.
    assert (E4 : 4 * xm = Tv (Wd b [pB; pC; pA] m ++ [pD])) by (rewrite Tv_app; cbn [length Tv tdg]; fold xm; lia).
    rewrite E4.
    assert (Hne : Wd b [pB; pC; pA] m <> []) by (unfold Wd; destruct b; discriminate).
    destruct (Wd b [pB; pC; pA] m) as [|x w] eqn:EW; [contradiction|]. cbn [tl] in E1. cbn [length] in L5.
    change ((x :: w) ++ [pD]) with ([x] ++ (w ++ [pD])).
    rewrite (lowW_eq (h + 1) [x] (w ++ [pD])).
    + exact (okS_okb _ _ _ E1).
    + pose proof (Wd_NF b [pB; pC; pA] m ltac:(repeat constructor)) as HN. rewrite EW in HN. inversion HN as [|? ? Hx Hw].
      apply Forall_app. split; [exact Hw|repeat constructor].
    + rewrite length_app. cbn [length]. lia. }
  rewrite A1, A2, A3, A4, A5, A6, A7, C8, A9, C10. reflexivity.
Qed.
End Kappa.
End lin3e35_mwin.

Module lin3e36_word.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e19_head lin3e19_can lin3e19_cert lin3e21_pass lin3e22_climb lin3e35_wok lin3e35_mwin.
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
  assert (Hj : (1 <= j)%nat) by (clear - H1 H2; lia). subst j.
  replace (lowW (Tv we) (length w)) with we by (rewrite <- Hle; symmetry; apply lowW_Tv; exact Hne).
  rewrite (lowW_Tv w Hn), Ho, Hw, Hoe.
  destruct w as [|x v]; [cbn in Hj; lia|]. destruct we as [|xe ve]; [cbn in Hle; (clear - Hle; lia)|].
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
    rewrite E1. replace (64 * v - (2 * y - 64 * v)) with e by (clear - E1 Hv TE TY; lia). apply N.mod_small. lia.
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
End lin3e36_word.
