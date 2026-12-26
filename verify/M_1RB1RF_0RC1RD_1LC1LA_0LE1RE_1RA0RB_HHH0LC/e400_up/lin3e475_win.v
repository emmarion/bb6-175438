From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e22_climb lin3e28_crit lin3e28_merge lin3e35_kap lin3e35_wok.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_mwin lin3e36_word lin3e475_extra.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition reduced (bb : bool) (t : list ps) (mm : nat) : list ps :=
  if bb then pB :: pC :: pD :: altT t mm else pB :: pD :: lin3k_phi.pA :: altT t mm.
Lemma reduced_len bb t mm : length (reduced bb t mm) = (2 * mm + length t + 3)%nat.
Proof. unfold reduced. destruct bb; cbn [length]; rewrite altT_len; lia. Qed.
Lemma reduced_NF bb t mm : NF t -> NF (reduced bb t mm).
Proof. intro H. unfold reduced. destruct bb; repeat constructor; apply altT_NF; exact H. Qed.
Lemma reduced_Tv15 bb t mm : 15 * Tv (reduced bb t mm) + 32 * 4 ^ N.of_nat (length t) =
  15 * Tv t + (if bb then 2192 else 2132) * 4 ^ N.of_nat (2 * mm + length t).
Proof.
  pose proof (altT_Tv t mm) as E. unfold reduced. destruct bb; cbn [Tv tdg length]; rewrite altT_len;
    replace (N.of_nat (S (S (S (2 * mm + length t))))) with (N.succ (N.succ (N.succ (N.of_nat (2 * mm + length t))))) by lia;
    replace (N.of_nat (S (S (2 * mm + length t)))) with (N.succ (N.succ (N.of_nat (2 * mm + length t)))) by lia;
    replace (N.of_nat (S (2 * mm + length t))) with (N.succ (N.of_nat (2 * mm + length t))) by lia;
    rewrite !N.pow_succ_r'; lia.
Qed.
Lemma reduced_okS bb t mm l0 s0 : okS t = Some (l0, s0) -> 2 <= s0 ->
  (exists l s, okS (reduced bb t mm) = Some (l, s)) /\ (exists l s, okS (tl (reduced bb t mm)) = Some (l, s)).
Proof.
  intros Ht Hs. destruct (okS_alt t _ _ Ht mm) as (s1 & E0 & Hs1).
  pose proof (LpN_pos (length (altT t mm))) as Hp. unfold reduced. destruct bb; cbn [tl].
  - pose proof (okS_D _ _ _ E0) as E1. pose proof (okS_C _ _ _ E1) as E2. pose proof (okS_B _ _ _ E2) as E3.
    split; eexists _, _; [exact E3|exact E2].
  - pose proof (okS_A _ _ _ E0 ltac:(lia)) as E1. pose proof (okS_D _ _ _ E1) as E2. pose proof (okS_B _ _ _ E2) as E3.
    split; eexists _, _; [exact E3|exact E2].
Qed.
Lemma reduced_tl bb t mm v : tl (reduced bb t mm) ++ v = tl (reduced bb (t ++ v) mm).
Proof. unfold reduced. destruct bb; cbn [tl app]; rewrite altT_app; reflexivity. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let h := hK ka.
Let m := Nat.div2 ka.
Let b := Nat.odd ka.
Let v := 4 ^ N.of_nat (2 * m).
Let xm := Tv (reduced b [pB; pC; pA] m).
Let T4 := Tv (reduced b [pB; pB; pD] m).
Let M := 4 ^ N.of_nat (S (S h)).
Lemma reduced_x : 15 * xm = (if b then 140288 else 136448) * v + 292.
Proof.
  pose proof (reduced_Tv15 b [pB; pC; pA] m) as E. cbn [length Tv tdg] in E. pose proof (powv ka Hk 3) as V. fold m v in V. rewrite V in E. fold xm in E.
  change (4 ^ N.of_nat 3) with 64 in E. change (4 ^ N.of_nat 2) with 16 in E. change (4 ^ N.of_nat 1) with 4 in E. destruct b; lia.
Qed.
Lemma reduced_t : 15 * T4 = (if b then 140288 else 136448) * v + 352.
Proof.
  pose proof (reduced_Tv15 b [pB; pB; pD] m) as E. cbn [length Tv tdg] in E. pose proof (powv ka Hk 3) as V. fold m v in V. rewrite V in E. fold T4 in E.
  change (4 ^ N.of_nat 3) with 64 in E. change (4 ^ N.of_nat 2) with 16 in E. change (4 ^ N.of_nat 1) with 4 in E. destruct b; lia.
Qed.
Lemma reduced_dm :
 Z.to_N ((12*Z.of_nat P+16+4*alt_res ka) mod 4^Z.of_nat (S (S h)))=M-xm.
Proof.
 pose proof (dm_K ka Hk) as D. pose proof (Exv ka Hk) as X.
 pose proof (EM ka Hk) as L. pose proof (v_ge ka Hk) as V.
 fold P h b m v M in D,X,L,V.
 set (old:=Tv (Wd b [pB;pC;pA] m)) in *.
 pose proof reduced_x as E.
 assert (A:old=xm+4096*v) by (destruct b;lia).
 assert (F:old<M) by (destruct b;lia).
 assert (B:(4^Z.of_nat (S (S h))=4*mZ h)%Z).
 { unfold mZ. rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia. reflexivity. }
 assert (C:(Z.of_N M=4*mZ h)%Z).
 { unfold M. rewrite N2Z.inj_pow,nat_N_Z. exact B. }
 assert (G:(4*high_digit ka=4096*Z.of_N v)%Z).
 { assert (U:(mZ h=4*high_digit ka)%Z).
   { unfold mZ,high_digit,h. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
   lia. }
 pose proof (mZ_pos h) as S0.
 unfold alt_res. fold h. rewrite B in D |- *.
 rewrite <- (Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r.
 unfold shifted. replace (12*Z.of_nat P+16+4*(clK ka+high_digit ka))%Z
   with ((12*Z.of_nat P+16+4*clK ka)+4*high_digit ka)%Z by ring.
 rewrite <- Zplus_mod_idemp_l.
 apply N2Z.inj. apply (f_equal Z.of_N) in D.
 rewrite !Z2N.id in D |- * by (apply Z.mod_pos_bound;lia).
 rewrite D. rewrite Z.mod_small by lia. lia.
Qed.
Theorem shifted_window : mwin true P (ka + 4) h (Z.to_N ((12 * Z.of_nat P + 16 + 4 * alt_res ka) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof.
  rewrite reduced_dm. pose proof reduced_x as EX. pose proof reduced_t as ET.
  pose proof (EM ka Hk) as EMv. pose proof (v_ge ka Hk) as Hv.
  pose proof (h_m ka Hk) as Eh. pose proof (ka_m ka Hk) as Eka. pose proof (u_v ka Hk) as Eu.
  fold b m h M v in EMv,Hv,Eh,Eka,Eu.
  pose proof (powv ka Hk 5) as PW. fold m v in PW.
  pose proof (P_l ka) as EP. fold P in EP. pose proof (lK_4 ka ltac:(lia)) as El.
  assert (HxM : xm + 60 <= M) by (destruct b; lia).
  assert (Ht4 : xm + 4 = T4) by (destruct b; lia).
  unfold mwin. cbv zeta. fold M.
  replace ((M + 4 - (M - xm)) mod M) with T4 by (rewrite <- Ht4; replace (M + 4 - (M - xm)) with (xm + 4) by lia; symmetry; apply N.mod_small; lia).
  replace ((M - (M - xm)) mod M) with xm by (replace (M - (M - xm)) with xm by lia; symmetry; apply N.mod_small; lia).
  assert (L4 : length (reduced b [pB; pB; pD] m) = S h) by (rewrite reduced_len; cbn [length]; lia).
  assert (L5 : length (reduced b [pB; pC; pA] m) = S h) by (rewrite reduced_len; cbn [length]; lia).
  assert (A1 : Nat.leb 2 (ka + 4) = true).
  { apply Nat.leb_le. lia. }
  assert (A2 : Nat.leb (ka + 4) h = true).
  { apply Nat.leb_le. lia. }
  assert (A3 : Nat.leb (2 * (ka + 4) + h + 2) P = true).
  { apply Nat.leb_le. unfold P, PK, P0K. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl. lia. }
  assert (A4 : (4 * N.of_nat (2 * P + 1) + 7 <=? 4 ^ N.of_nat (ka + 4)) = true).
  { apply N.leb_le. replace (N.of_nat (ka + 4)) with (N.of_nat ka + 4) by lia. rewrite N.pow_add_r. change (4 ^ 4) with 256. lia. }
  assert (A5 : ((M - xm) mod 4 =? 0) = true).
  { apply N.eqb_eq. pose proof (Tv_mod4 (reduced b [pB; pC; pA] m)) as Hx4. fold xm in Hx4.
    assert (Ex : xm = 4 * (xm / 4)) by (pose proof (N.div_mod xm 4 ltac:(lia)); lia).
    replace (M - xm) with ((4096 * v - xm / 4) * 4) by lia. apply N.Div0.mod_mul. }
  assert (A6 : negb (M - xm =? 0) = true).
  { apply negb_true_iff. apply N.eqb_neq. lia. }
  assert (A7 : (T4 mod 64 =? 32) = true).
  { apply N.eqb_eq. unfold T4, reduced. destruct b.
    + change (pB :: pC :: pD :: altT [pB; pB; pD] m) with ([pB; pC; pD] ++ altT [pB; pB; pD] m).
      change (altT [pB; pB; pD] m) with (altT ([] ++ [pB; pB; pD]) m).
      rewrite <- (altT_app [] [pB; pB; pD] m), app_assoc, Tv_app. cbn [length Tv tdg]. change (4 ^ N.of_nat 3) with 64.
      change (4 ^ N.of_nat 2) with 16. change (4 ^ N.of_nat 1) with 4.
      match goal with |- (?p * Tv ?w + ?c) mod 64 = 32 => replace (p * Tv w + c) with (160 + Tv w * 64) by lia end.
      rewrite N.Div0.mod_add. reflexivity.
    + change (pB :: pD :: lin3k_phi.pA :: altT [pB; pB; pD] m) with ([pB; pD; lin3k_phi.pA] ++ altT [pB; pB; pD] m).
      change (altT [pB; pB; pD] m) with (altT ([] ++ [pB; pB; pD]) m).
      rewrite <- (altT_app [] [pB; pB; pD] m), app_assoc, Tv_app. cbn [length Tv tdg]. change (4 ^ N.of_nat 3) with 64.
      change (4 ^ N.of_nat 2) with 16. change (4 ^ N.of_nat 1) with 4.
      match goal with |- (?p * Tv ?w + ?c) mod 64 = 32 => replace (p * Tv w + c) with (160 + Tv w * 64) by lia end.
      rewrite N.Div0.mod_add. reflexivity. }
  assert (C8 : crB4 (S P) (S h) T4 = true).
  { unfold crB4.
    assert (EL : lowW T4 (S h) = reduced b [pB; pB; pD] m) by (unfold T4; rewrite <- L4; apply lowW_Tv; apply reduced_NF; repeat constructor).
    rewrite EL. destruct (proj1 (reduced_okS b [pB; pB; pD] m _ _ eq_refl ltac:(lia))) as (l1 & s1 & E1).
    rewrite (okS_okb _ _ _ E1). cbn [andb]. apply N.leb_le. fold T4. change (4 ^ N.of_nat (S (S h))) with M. destruct b; lia. }
  assert (A9 : negb ((xm / 4 ^ N.of_nat h) mod 4 =? 3) = true).
  { apply negb_true_iff. apply N.eqb_neq. rewrite Eh, PW. change (4 ^ N.of_nat 5) with 1024.
    assert (EQd : (if b then 9 else 8) = xm / (1024 * v)).
    { apply (N.div_unique _ _ _ (xm - (if b then 9216 else 8192) * v)); destruct b; lia. }
    rewrite <- EQd. destruct b; discriminate. }
  assert (C10 : okb (lowW (4 * xm) (h + 1)) = true).
  { destruct (proj2 (reduced_okS b [pB; pC; pA; pD] m _ _ eq_refl ltac:(lia))) as (l1 & s1 & E1).
    change [pB; pC; pA; pD] with ([pB; pC; pA] ++ [pD]) in E1. rewrite <- reduced_tl in E1.
    assert (E4 : 4 * xm = Tv (reduced b [pB; pC; pA] m ++ [pD])) by (rewrite Tv_app; cbn [length Tv tdg]; fold xm; lia).
    rewrite E4.
    assert (Hne : reduced b [pB; pC; pA] m <> []) by (unfold reduced; destruct b; discriminate).
    destruct (reduced b [pB; pC; pA] m) as [|x w] eqn:EW; [contradiction|]. cbn [tl] in E1. cbn [length] in L5.
    change ((x :: w) ++ [pD]) with ([x] ++ (w ++ [pD])).
    rewrite (lowW_eq (h + 1) [x] (w ++ [pD])).
    + exact (okS_okb _ _ _ E1).
    + pose proof (reduced_NF b [pB; pC; pA] m ltac:(repeat constructor)) as HN. rewrite EW in HN. inversion HN as [|? ? Hx Hw].
      apply Forall_app. split; [exact Hw|repeat constructor].
    + rewrite length_app. cbn [length]. lia. }
  rewrite A1, A2, A3, A4, A5, A6, A7, C8, A9, C10. reflexivity.
Qed.
End Kappa.
