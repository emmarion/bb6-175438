(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e17_to_e19_step e19_to_e21_chk e21_to_e36_cells e22_to_e55_even
 e26_to_e485_digits.
From L3 Require lin3e36_deb lin3e36_res.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e36_resK.
Import lin3r_rules lin3t_round lin3k_phi lin3e16_res lin3e19_cert lin3e21_res lin3e21_chk lin3e26_step lin3e30_gen lin3e35_kap lin3e35_hcr lin3e36_deb
 lin3e36_res.
Definition G0K (ka : nat) : N := GK ka (i0K ka).
Definition fitsK (ka nn : nat) : Prop := (1 <= nn)%nat /\ (4 * (i0K ka + nn) + 2 * ka + 8 <= PbK ka)%nat.
Section Kappa.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Let P0 := P0K ka.
Let d := dK ka.
Let G0 := G0K ka.
Let kc := kcK ka.
Let j := (ka + 3)%nat.
Lemma resB_ok : resB P0 j j d G0 nn (nn - 1) kc = true.
Proof. destruct Hfit as [H1 H2]. exact (resB_K ka nn Hk H1 H2). Qed.
Theorem resv_loop_K l0 R :
  cfgR l0 2 (enc (phiO P0 (2 * Lp P0 - 2))) (memR P0 4 (map (fun k => N.to_nat (GK ka (i0K ka + k))) (rev (seq 0 (S nn)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P0 d G0 k, Wk P0 d G0 k)) (seq 0 (S nn)))) 2 (enc (phiO P0 (2 * Lp P0 - 2))) R.
Proof.
  pose proof (resB_loop_deb P0 j j d G0 nn (nn - 1) kc resB_ok l0 R (debB_K ka Hk)) as H.
  assert (Hd : debc P0 = 4%nat) by exact (debc_K ka Hk). rewrite Hd in H.
  replace (map (fun k => N.to_nat (GK ka (i0K ka + k))) (rev (seq 0 (S nn))))
    with (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S nn)))); [exact H|].
  apply map_ext. intro k. unfold d, G0, G0K. rewrite (gk_GK ka Hk). reflexivity.
Qed.
Theorem ResOK_K cnt a : (4 <= a)%nat -> (a + 2 * cnt <= nn + 1)%nat ->
  ResOK P0 (c1Z P0 d kc) (kpZ P0 kc) kc j j (Z.of_nat (rk P0 d G0 (a - 4))) (Z.of_nat (rk P0 d G0 (a - 2))) (chks P0 d G0 a cnt).
Proof.
  intros Ha Hm. destruct Hfit as [H1 _]. exact (ResOK_res P0 j j d G0 nn (nn - 1) kc resB_ok cnt a Ha ltac:(lia)).
Qed.
End Kappa.
End lin3e36_resK.

Module lin3e78_old.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e16_child lin3e21_chk lin3r13_psi lin3s7_blk lin3e23_seq lin3e19_land lin3e35_kap lin3e36_deb
 lin3e35_hcr lin3e36_ar lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e21_pass.
Local Open Scope Z_scope. Local Open Scope N_scope.
Lemma Tv_repA k t : Tv (repeat lin3k_phi.pA k ++ t) + p4 (S (length t)) = p4 (S (k + length t)) + Tv t.
Proof.
  induction k as [|k IH]; [cbn [repeat app Nat.add]; lia|].
  cbn [repeat app Tv]. rewrite length_app, repeat_length. cbn [tdg].
  replace (S k + length t)%nat with (S (k + length t)) by lia. rewrite (pow4_S (S (k + length t))). lia.
Qed.
Lemma sD_repA k t : sD (repeat lin3k_phi.pA k ++ t) = 3 * N.of_nat k + sD t.
Proof. induction k as [|k IH]; [cbn; lia|]. cbn [repeat app sD dlt]. rewrite IH. lia. Qed.
Lemma NF_repA k : NF (repeat lin3k_phi.pA k).
Proof. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst. reflexivity. Qed.
Lemma okW_ext u t : NF (u ++ t) -> okW t -> sD (u ++ t) + 7 + Tv t <= p4 (S (length t)) -> okW (u ++ t).
Proof.
  intros Hn Hok.
  induction u as [|y u IH]; intro Hs; [exact Hok|].
  inversion Hn as [|? ? Hy Hn']; subst.
  cbn [app okW]. split.
  - apply IH; [exact Hn'|]. pose proof (sD_suffix [y] (u ++ t)). cbn [app] in *. lia.
  - destruct y; try exact I; cbn in Hy; try discriminate.
    pose proof (T_rel (u ++ t)) as ET.
    rewrite Tv_app in ET.
    pose proof (Tv_bnd u) as Hu.
    pose proof (lin3e0_fastphi.LpN_q (length (u ++ t))) as HL.
    rewrite length_app in HL |- *.
    replace (N.of_nat (S (length u + length t))) with (N.of_nat (S (length u)) + N.of_nat (length t)) in HL by lia.
    rewrite N.pow_add_r in HL.
    cbn [app sD dlt] in Hs. rewrite (pow4_S (length t)) in Hs.
    set (A := 4 ^ N.of_nat (length t)) in *. set (B := 4 ^ N.of_nat (S (length u))) in *.
    assert (A * Tv u + 4 * A <= B * A) by nia.
    lia.
Qed.
Lemma p4_lin a : (3 <= a)%nat -> 8 * N.of_nat a + 3 <= p4 a.
Proof.
  induction 1 as [|a Ha IH]; [cbn; lia|]. rewrite pow4_S. lia.
Qed.
Definition sO (ka i : nat) : N := 40 * lK ka + 84 + cK ka * Ai i.
Definition wKN (ka : nat) : N := 46 * LpN (ka - 2) + 14.
Lemma wKN_eq ka : N.of_nat (wK ka) = wKN ka.
Proof. unfold wK, wKN. lia. Qed.
Definition OldP (ka i Nw : nat) : Prop :=
  (S Nw <= wK ka)%nat /\ sO ka i < p4 (S Nw) /\ okW (lowW (p4 (S Nw) - sO ka i) Nw) /\
  3 * N.of_nat (wK ka - 1 - Nw) + sD (lowW (p4 (S Nw) - sO ka i) Nw) + 7 <= sO ka i.
Section Old.
Variables (ka i Nw : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hi : (i <= i0K ka)%nat.
Hypothesis HB : OldP ka i Nw.
Let P := P0K ka.
Let d := dK ka.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Let E := Z.of_N (16 ^ N.of_nat i).
Let A := Z.of_N (Ai i).
Let Y := Cn P - GK ka i.
Let m := wK ka.
Let s := sO ka i.
Let t := lowW (p4 (S Nw) - s) Nw.
Lemma o_parts : (S Nw <= m)%nat /\ s < p4 (S Nw) /\ okW t /\ 3 * N.of_nat (m - 1 - Nw) + sD t + 7 <= s.
Proof. exact HB. Qed.
Lemma o_AE : (5 * A + 1 = E)%Z.
Proof. unfold A, E. rewrite <- (Ai_5 i). lia. Qed.
Lemma o_E1 : (1 <= E)%Z.
Proof. unfold E. pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)). lia. Qed.
Lemma o_sz : (256 * ((3 * l + 1) * E) <= W)%Z.
Proof.
  pose proof (Pb_val ka Hk) as EP. pose proof (lK_lin ka Hk) as L. pose proof (lK_ge ka Hk) as L21.
  assert (H : (4 * i + 2 * ka + 8 <= PbK ka)%nat).
  { unfold i0K in Hi. pose proof (Nat.Div0.mul_div_le ka 2). lia. }
  pose proof (W_sz ka Hk i H) as X. unfold l, W, E. rewrite <- (uZ ka Hk). lia.
Qed.
Lemma o_sZ : Z.of_N s = (40 * l + 84 + cz l * A)%Z.
Proof. unfold s, sO. rewrite !N2Z.inj_add, !N2Z.inj_mul, (cZ ka Hk). reflexivity. Qed.
Lemma o_lW : (21 <= l)%Z /\ (3 * l + 1 <= W)%Z.
Proof. split; [apply (lZ ka Hk) | apply (WuZ ka Hk)]. Qed.
Lemma o_C0 : (0 <= Cz P)%Z.
Proof.
  destruct o_lW as [Hl HW]. unfold P. rewrite (CzZ ka Hk). fold l W. unfold Czz.
  assert (H : (W * 64 <= W * W)%Z) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Lemma o_le : GK ka i <= Cn P.
Proof.
  apply N2Z.inj_le. rewrite (GKZ ka Hk). fold l W E A.
  destruct o_lW as [Hl HW]. pose proof o_C0 as HC.
  unfold Cn. rewrite Z2N.id by exact HC. unfold P. rewrite (CzZ ka Hk). fold l W.
  apply sz_gmax; [exact Hl | apply o_E1 | apply o_AE | apply o_sz].
Qed.
Lemma o_YZ : Z.of_N Y = (2 * (W * W) + 2 * W - 2 * cz l * W * E - Z.of_N s)%Z.
Proof.
  unfold Y. rewrite (N2Z.inj_sub _ _ o_le), (GKZ ka Hk). fold l W E A.
  unfold Cn. rewrite Z2N.id by exact o_C0. unfold P. rewrite (CzZ ka Hk). fold l W. rewrite o_sZ. unfold Czz, Gz. ring.
Qed.
Lemma o_Wm : WK ka = p4 m.
Proof. pose proof (W_w ka Hk) as H. fold m in H. rewrite pow4_S in H. lia. Qed.
Lemma o_m1 : (1 <= m)%nat.
Proof. destruct o_parts as (H & _). lia. Qed.
Let W4 := Z.of_N (p4 (m - 1)).
Let cq := (87 + 30 * (3 * l + 1))%Z.
Let s4 := (10 * lK ka + 21 + (87 + 30 * uK ka) * Ai i)%N.
Lemma o_W4 : (W = 4 * W4)%Z /\ (1 <= W4)%Z.
Proof.
  pose proof o_m1. unfold W, W4. rewrite o_Wm. replace m with (S (m - 1)) at 1 by lia. rewrite pow4_S.
  pose proof (lin3e19_can.p4_pos (m - 1)). lia.
Qed.
Lemma o_s4 : s = 4 * s4.
Proof. unfold s, sO, s4, cK. lia. Qed.
Lemma o_czE : (2 * (cz l * E) <= W)%Z /\ (1 <= cz l * E)%Z.
Proof.
  destruct o_lW as [Hl HW]. pose proof o_sz as S1. pose proof o_E1 as E1.
  assert (H64 : (64 * E <= (3 * l + 1) * E)%Z) by (apply Z.mul_le_mono_nonneg_r; lia).
  unfold cz. replace ((348 + 120 * (3 * l + 1)) * E)%Z with (348 * E + 120 * ((3 * l + 1) * E))%Z by ring.
  set (uE := ((3 * l + 1) * E)%Z) in *. lia.
Qed.
Lemma o_sW : s < p4 m.
Proof.
  destruct o_parts as (H1 & H2 & _).
  assert (p4 (S Nw) <= p4 m) by (apply N.pow_le_mono_r; lia). lia.
Qed.
Lemma o_dec : exists tt : Z, (0 <= tt)%Z /\ (Z.of_N Y = 4 * W * tt + (2 * W - Z.of_N s))%Z.
Proof.
  destruct o_W4 as [EW HW4]. destruct o_czE as [HC1 HC2].
  exists (2 * W4 - 2 * (cq * E))%Z. split.
  - assert (Ec : (cz l * E = 4 * (cq * E))%Z) by (unfold cz, cq; ring). lia.
  - rewrite o_YZ. rewrite EW at 2. unfold cz, cq. ring.
Qed.
Lemma o_mod4 : Y mod 4 = 0.
Proof.
  destruct o_dec as (tt & Ht & EY). destruct o_W4 as [EW HW4]. pose proof o_sW as SW. rewrite <- o_Wm in SW.
  assert (E4 : (Z.of_N Y = 4 * (W * tt + (2 * W4 - Z.of_N s4)))%Z) by (rewrite EY, o_s4, N2Z.inj_mul; change (Z.of_N 4) with 4%Z; lia).
  assert (Hp : (0 <= W * tt + (2 * W4 - Z.of_N s4))%Z).
  { assert (0 <= W * tt)%Z by (apply Z.mul_nonneg_nonneg; unfold W; lia). rewrite o_s4 in SW. unfold W in EW. lia. }
  assert (EN : Y = 4 * Z.to_N (W * tt + (2 * W4 - Z.of_N s4))) by lia.
  rewrite EN, N.mul_comm. apply N.Div0.mod_mul.
Qed.
Lemma o_modm : Y mod p4 (S m) = 2 * p4 m - s.
Proof.
  destruct o_dec as (tt & Ht & EY). pose proof o_sW as SW.
  apply N2Z.inj. rewrite N2Z.inj_mod, pow4_S, <- o_Wm. rewrite N2Z.inj_mul. change (Z.of_N 4) with 4%Z. fold W.
  rewrite <- o_Wm in SW. assert (SW2 : s <= 2 * WK ka) by lia. rewrite (N2Z.inj_sub _ _ SW2), N2Z.inj_mul. change (Z.of_N 2) with 2%Z. fold W.
  symmetry. apply (Z.mod_unique _ _ tt); [left; unfold W; lia | rewrite EY; ring].
Qed.
Lemma o_lt : Y < 2 * p4 (S P).
Proof.
  apply N2Z.inj_lt. rewrite N2Z.inj_mul, lin3e21_reg.p4_Zr. unfold P. rewrite (WWZ ka Hk). fold W. change (Z.of_N 2) with 2%Z.
  rewrite o_YZ. destruct o_czE as [HC1 HC2]. destruct o_lW as [Hl HW].
  replace (2 * cz l * W * E)%Z with (2 * (W * (cz l * E)))%Z by ring.
  assert (H : (W * 1 <= W * (cz l * E))%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Hs : 1 <= s) by (rewrite o_s4; unfold s4; lia). lia.
Qed.
Lemma o_t : NF t /\ length t = Nw /\ Tv t + s = p4 (S Nw).
Proof.
  destruct o_parts as (H1 & H2 & _).
  split; [apply lin3r20_jumpc.NF_lowW|]. split; [apply lowW_length|].
  assert (H4 : (p4 (S Nw) - s) mod 4 = 0).
  { rewrite o_s4, pow4_S. replace (4 * p4 Nw - 4 * s4) with ((p4 Nw - s4) * 4) by lia. apply N.Div0.mod_mul. }
  destruct (lin3e19_can.dec_val Nw (p4 (S Nw) - s) H4 ltac:(lia)) as [_ ET]. fold t in ET.
  assert (Eh : lin3e19_can.hOf Nw (p4 (S Nw) - s) = 1).
  { unfold lin3e19_can.hOf. rewrite N.div_small; [reflexivity|]. rewrite o_s4 in *. pose proof (lin3e19_can.p4_pos (S Nw)). lia. }
  rewrite Eh in ET. unfold hvO in ET. lia.
Qed.
Lemma o_low : lowW Y m = pC :: repeat lin3k_phi.pA (m - 1 - Nw) ++ t.
Proof.
  destruct o_parts as (H1 & H2 & _). destruct o_t as (Nt & Lt & Tt). pose proof o_sW as SW.
  rewrite <- (lin3r14_win.lowW_mod Y m (S m) ltac:(lia)). rewrite o_modm.
  set (v := pC :: repeat lin3k_phi.pA (m - 1 - Nw) ++ t).
  assert (Lv : length v = m) by (unfold v; cbn [length]; rewrite length_app, repeat_length, Lt; lia).
  assert (Nv : NF v) by (unfold v; constructor; [reflexivity|]; apply NF_app; split; [apply NF_repA | exact Nt]).
  assert (Tvv : Tv ([] ++ v) = 2 * p4 m - s).
  { cbn [app]. unfold v. cbn [Tv tdg]. rewrite length_app, repeat_length, Lt.
    pose proof (Tv_repA (m - 1 - Nw) t) as TR. rewrite Lt in TR.
    replace (S (m - 1 - Nw + Nw)) with m in * by lia. lia. }
  rewrite <- Tvv. apply lowW_eq; assumption.
Qed.
Lemma o_ok : okW (lowW Y P).
Proof.
  destruct o_parts as (H1 & H2 & H3 & H4). destruct o_t as (Nt & Lt & Tt).
  assert (HmP : (P = (P - m) + m)%nat /\ (S P = 2 * m)%nat).
  { pose proof (Pb_w ka Hk) as EPb. unfold PbK in EPb. fold P m in EPb. lia. }
  destruct HmP as [HmP HPm].
  destruct (lin3e19_can.lowW_hi (P - m) m Y) as [u Eu]. rewrite <- HmP in Eu. rewrite o_low in Eu.
  pose proof (lin3r20_jumpc.NF_lowW Y P) as NFY. rewrite Eu in NFY |- *.
  assert (Lr : length (repeat lin3k_phi.pA (m - 1 - Nw) ++ t) = (m - 1)%nat) by (rewrite length_app, repeat_length, Lt; lia).
  apply okW_crit.
  - exact NFY.
  - cbn [okW]. split; [|exact I]. apply okW_ext.
    + apply NF_app. split; [apply NF_repA | exact Nt].
    + exact H3.
    + rewrite sD_repA, Lt. lia.
  - discriminate.
  - rewrite Lr. replace (S (m - 1)) with m by lia.
    pose proof (lin3r14_win.sD_NF_bnd _ NFY) as B.
    assert (LL : length (u ++ pC :: repeat lin3k_phi.pA (m - 1 - Nw) ++ t) = P) by (rewrite <- Eu; apply lowW_length). rewrite LL in B.
    assert (M2 : (3 <= m)%nat).
    { pose proof (lK_ge ka Hk). pose proof (Pb_val ka Hk) as EP. unfold PbK in EP. fold P in EP. lia. }
    pose proof (p4_lin m M2). lia.
Qed.
Theorem old_pass : PassOK P (N.to_nat (GK ka i)) (nk P d (GK ka 0) i) (Wk P d (GK ka 0) i).
Proof.
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; lia).
  assert (Hg : 1 <= GK ka i).
  { apply N2Z.inj_le. rewrite (GKZ ka Hk). destruct o_lW as [Hl HW]. apply Gz_pos; [exact Hl | apply o_E1 | lia | exact HW]. }
  assert (EY : (Z.of_N Y = psi (FO P tE) (s0N P) - Z.of_N (GK ka i) + (4 * Z.of_nat P + 9))%Z).
  { unfold Y. rewrite (N2Z.inj_sub _ _ o_le). unfold Cn. rewrite Z2N.id by exact o_C0. unfold Cz. rewrite psiO_cells. lia. }
  destruct (pass_num P (GK ka i) Y HP Hg EY o_mod4 o_lt o_ok) as (_ & _ & H).
  unfold nk, Wk, wk, hk, Yk. unfold d. rewrite (gk_GK ka Hk 0 i). cbn [Nat.add]. exact H.
Qed.
End Old.
Definition chk (ka i : nat) : nat * list ps := (nk (P0K ka) (dK ka) (GK ka 0) i, Wk (P0K ka) (dK ka) (GK ka 0) i).
Definition OldOK (ka : nat) : Prop := forall i, (i < i0K ka)%nat -> exists Nw, OldP ka i Nw.
Lemma chk_shift ka a k : (3 <= ka)%nat ->
  (nk (P0K ka) (dK ka) (GK ka a) k, Wk (P0K ka) (dK ka) (GK ka a) k) = chk ka (a + k).
Proof.
  intro Hk. unfold chk, nk, Wk, wk, hk, Yk. rewrite (gk_GK ka Hk a k), (gk_GK ka Hk 0 (a + k)). reflexivity.
Qed.
Lemma resN_app l A : forall B, resN l (A ++ B) = resN (resN l B) A.
Proof. induction A as [|[n W] A IH]; intro B; [reflexivity|]. cbn [app resN]. rewrite IH. reflexivity. Qed.
Lemma map_seq_shift {T} (f : nat -> T) b : forall a, map f (seq a b) = map (fun k => f (a + k)%nat) (seq 0 b).
Proof.
  induction b as [|b IH]; intro a; [reflexivity|]. cbn [seq map]. rewrite Nat.add_0_r. f_equal.
  rewrite (IH (S a)), <- seq_shift, map_map. apply map_ext. intro k. f_equal. lia.
Qed.
Lemma memR_app P c A : forall B R, memR P c (A ++ B) R = memR P c A (memR P c B R).
Proof. induction A as [|g A IH]; intros B R; [reflexivity|]. cbn [app memR]. rewrite IH. reflexivity. Qed.
Theorem old_loop ka : (3 <= ka)%nat -> OldOK ka -> forall l0 R,
  cfgR l0 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2)))
       (memR (P0K ka) 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 0 (i0K ka)))) R) -[tm]->*
  cfgR (resN l0 (map (chk ka) (seq 0 (i0K ka)))) 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2))) R.
Proof.
  intros Hk HO l0 R.
  assert (HP : (1 <= P0K ka)%nat) by (unfold P0K; lia).
  pose proof (deb_dsweep (P0K ka) (debB_K ka Hk)) as Hd. rewrite (debc_K ka Hk) in Hd.
  pose proof (e16_loop (P0K ka) 4 HP Hd (map (fun i => (N.to_nat (GK ka i), chk ka i)) (rev (seq 0 (i0K ka)))) l0 R) as X.
  rewrite !map_map in X. cbn [fst snd] in X. rewrite <- map_rev, rev_involutive in X. apply X.
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (i & <- & Hi). apply in_rev, in_seq in Hi.
  cbn [fst snd chk]. destruct (HO i ltac:(lia)) as [Nw HN].
  exact (old_pass ka i Nw Hk ltac:(lia) HN).
Qed.
Lemma chunks_join ka nn l0 : (3 <= ka)%nat ->
  resN (resN l0 (map (fun k => (nk (P0K ka) (dK ka) (G0K ka) k, Wk (P0K ka) (dK ka) (G0K ka) k)) (seq 0 (S nn)))) (map (chk ka) (seq 0 (i0K ka)))
  = resN l0 (map (chk ka) (seq 0 (i0K ka + S nn))).
Proof.
  intro Hk. rewrite <- resN_app, seq_app, map_app. cbn [Nat.add]. rewrite (map_seq_shift (chk ka) (S nn) (i0K ka)).
  do 2 f_equal. apply map_ext. intro k. apply chk_shift. exact Hk.
Qed.
End lin3e78_old.
