From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e28_crit lin3e28_merge lin3e35_kap lin3e35_cst lin3e35_hcr lin3e35_wok.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  change (4 ^ N.of_nat 3) with 64 in E. change (4 ^ N.of_nat 2) with 16 in E. change (4 ^ N.of_nat 1) with 4 in E. destruct b; lia.
Qed.
Lemma ET4 : 15 * T4 = (if b then 201728 else 197888) * v + 352.
Proof.
  pose proof (Wd_Tv15 b [pB; pB; pD] m) as E. cbn [length Tv tdg] in E. rewrite (powv 3) in E. fold T4 in E.
  change (4 ^ N.of_nat 3) with 64 in E. change (4 ^ N.of_nat 2) with 16 in E. change (4 ^ N.of_nat 1) with 4 in E. destruct b; lia.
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
  assert (HxM : xm + 60 <= M) by (destruct b; lia).
  assert (Ht4 : xm + 4 = T4) by (destruct b; lia).
  unfold mwin. cbv zeta. fold M.
  replace ((M + 4 - (M - xm)) mod M) with T4 by (rewrite <- Ht4; replace (M + 4 - (M - xm)) with (xm + 4) by lia; symmetry; apply N.mod_small; lia).
  replace ((M - (M - xm)) mod M) with xm by (replace (M - (M - xm)) with xm by lia; symmetry; apply N.mod_small; lia).
  assert (L4 : length (Wd b [pB; pB; pD] m) = S h) by (rewrite Wd_len; cbn [length]; lia).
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
    assert (Ex : xm = 4 * (xm / 4)) by (pose proof (N.div_mod xm 4 ltac:(lia)); lia).
    replace (M - xm) with ((4096 * v - xm / 4) * 4) by lia. apply N.Div0.mod_mul. }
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
    { apply (N.div_unique _ _ _ (xm - (if b then 13312 else 12288) * v)); destruct b; lia. }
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
