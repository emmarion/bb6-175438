From L3 Require Import b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d31_to_e16_pi d40_to_r20_jumpc e17_to_e19_step e19_chain_to_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3r14_win lin3s7_blk lin3e0_fastphi lin3e19_can.
Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3r20_jumpc lin3e0_fastphi
 lin3e19_land lin3e19_head lin3e19_chain lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition W0of (w : list ps) : list ps := match w with x :: v => rpf fK (plo x) v | [] => [] end.
Lemma rpf_app f v1 : forall b v2, rpf f b (v1 ++ v2) = rpu b v1 ++ rpf f (lastb b v1) v2.
Proof. induction v1 as [|y v1 IH]; intros b v2; [reflexivity|]. cbn [app rpf rpu lastb]. rewrite IH. reflexivity. Qed.
Lemma lastb_snoc u : forall b y, lastb b (u ++ [y]) = plo y.
Proof. induction u as [|z u IH]; intros b y; [reflexivity|]. cbn [app lastb]. apply IH. Qed.
Lemma W0of_low x u y v2 : W0of (x :: u ++ y :: v2) = rpu (plo x) (u ++ [y]) ++ W0of (y :: v2).
Proof.
  cbn [W0of]. replace (u ++ y :: v2) with ((u ++ [y]) ++ v2) by (rewrite <- app_assoc; reflexivity).
  rewrite rpf_app, lastb_snoc. reflexivity.
Qed.
Definition isAb (x : ps) : bool := match x with pA => true | _ => false end.
Definition w0okB (w : list ps) : bool := match w with z :: r => negb (isAb z) && okb (z :: r) | [] => false end.
Definition winB (n k0 j : nat) (y : N) : bool :=
  let M := p4 (S j) in let e := (M - (2 * y) mod M) mod M in
  (y mod 4 =? 0) && Nat.leb 1 k0 && Nat.leb k0 j && Nat.leb (2 * k0 + j + 2) n && (8 * N.of_nat n + 7 <=? p4 k0)
  && negb ((y / p4 j) mod 4 =? 3) && okb (lowW y j)
  && w0okB (W0of (lowW y j))
  && negb ((e / p4 j) mod 4 =? 3) && okb (lowW e j).
Lemma mod4_low Y j : (Y mod p4 (S j)) mod 4 = Y mod 4.
Proof. rewrite pow4_S, N.Div0.mod_mul_r, N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod. Qed.
Lemma mod_neg x t M : M <> 0 -> (x + t) mod M = 0 -> x mod M = (M - t mod M) mod M.
Proof.
  intros HM H. pose proof (N.div_mod t M HM) as Dt. pose proof (N.mod_lt t M HM) as Lt.
  assert (E : x + t + (M - t mod M) = x + (t / M + 1) * M) by (clear - Dt HM Lt;nia).
  rewrite <- (N.Div0.mod_add x (t / M + 1) M), <- E, <- N.Div0.add_mod_idemp_l, H. reflexivity.
Qed.
Lemma okW_W0 Y n j : (1 <= j)%nat -> (j < n)%nat -> w0okB (W0of (lowW Y j)) = true -> 4 * N.of_nat n + 7 <= p4 j ->
  okW (W0of (lowW Y n)).
Proof.
  intros Hj Hjn Hb Hs.
  destruct (lowW_hi (n - j) j Y) as [u Eu]. replace (n - j + j)%nat with n in Eu by lia.
  assert (Lu : length u = (n - j)%nat).
  { pose proof (f_equal (@length ps) Eu) as L. rewrite length_app, !lowW_length in L. lia. }
  destruct u as [|x u]; [cbn in Lu; lia|].
  destruct j as [|m]; [lia|]. rewrite lowW_S in Eu, Hb.
  set (y := pairOf ((Y / p4 (S m)) mod 4)) in *. set (v2 := lowW Y m) in *.
  rewrite Eu. cbn [app]. rewrite W0of_low.
  destruct (W0of (y :: v2)) as [|z r] eqn:EW; [discriminate|]. cbn [w0okB] in Hb. apply andb_prop in Hb as [Hz Hok].
  apply okW_crit.
  - rewrite <- EW. apply NF_app. split; [apply NF_rpu | apply NF_fK].
  - exact (okb_ok _ Hok).
  - intro E. subst z. discriminate.
  - assert (Lr : S (length r) = S m).
    { pose proof (f_equal (@length ps) EW) as L. cbn [W0of length] in L. rewrite rpf_length in L. unfold v2 in L.
      rewrite lowW_length in L. lia. }
    rewrite Lr.
    assert (NFw : NF (rpu (plo x) (u ++ [y]) ++ z :: r)) by (rewrite <- EW; apply NF_app; split; [apply NF_rpu | apply NF_fK]).
    pose proof (sD_NF_bnd _ NFw) as B. rewrite length_app, rpu_length, length_app in B. cbn [length] in B, Lu.
    assert (length r = m) by lia. lia.
Qed.
Theorem cert_numS P rho gbc c Yd Y k0 j :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 1 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> winB (S P) k0 j (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3) /\
  exists hf u, NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HP Hr Hg Ed EY EYv Hsz HW.
  set (n := S P) in *. unfold winB in HW. cbv zeta in HW.
  repeat (apply andb_prop in HW as [HW ?]).
  match goal with
  | H1 : okb (lowW ((p4 (S j) - _) mod _) j) = true, H2 : negb (((p4 (S j) - _) mod _ / p4 j) mod 4 =? 3) = true,
    H3 : w0okB _ = true, H4 : okb (lowW (Y mod _) j) = true, H5 : negb ((Y mod _ / p4 j) mod 4 =? 3) = true,
    H6 : (_ <=? p4 k0) = true, H7 : Nat.leb (2 * k0 + j + 2) n = true, H8 : Nat.leb k0 j = true,
    H9 : Nat.leb 1 k0 = true |- _ =>
      rename H1 into We, H2 into De, H3 into W0b, H4 into WY, H5 into DY, H6 into Hs0, H7 into Hn, H8 into Hkj, H9 into Hk0
  end.
  apply N.eqb_eq in HW. apply Nat.leb_le in Hk0, Hkj, Hn. apply N.leb_le in Hs0.
  apply negb_true_iff, N.eqb_neq in DY, De.
  rewrite mod4_low in HW.
  rewrite <- lin3r20_jumpc.lowW_mod in WY, W0b. rewrite (digit_mod Y j (S j) (Nat.lt_succ_diag_r j)) in DY.
  assert (Hpj : p4 k0 <= p4 j) by (apply N.pow_le_mono_r; [(clear;lia) | clear - Hkj; lia]).
  assert (Hs4 : 4 * N.of_nat n + 7 <= p4 j) by (clear - Hs0 Hpj; lia).
  assert (Hjn : (S j <= n)%nat) by (clear - Hn; lia). assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia).
  assert (HYlt : Y < p4 (S n)) by (rewrite (pow4_S n); pose proof (p4_pos n); clear - Hsz H; lia).
  assert (ETv : Tv (lowW Y n) = Y).
  { pose proof (Tv_lowW Y n) as E. rewrite HW, N.add_0_r, (N.mod_small _ _ HYlt) in E. exact E. }
  assert (Hjn' : (j <= n)%nat) by (clear - Hjn; lia).
  assert (HokJ : okW (lowW Y n)) by (apply (okW_low Y n j Hj1 Hjn' DY (okb_ok _ WY) Hs4)).
  assert (Hok0 : okW (W0of (lowW Y n))) by (apply (okW_W0 Y n j Hj1 Hjn W0b Hs4)).
  pose proof (NF_lowW Y n) as HnJ. pose proof (lowW_length Y n) as HlJ.
  destruct (lowW Y n) as [|x v] eqn:EwJ; [cbn in HlJ; unfold n in HlJ; discriminate|].
  cbn [W0of] in Hok0.
  set (e1 := 6 * p4 n - 2 * Y).
  assert (Hlo : p4 n <= e1) by (unfold e1; clear - Hsz; lia).
  assert (Hhi : e1 < 2 * p4 (S n)) by (unfold e1; rewrite (pow4_S n); pose proof (p4_pos n) as Hp; clear - Hp; lia).
  assert (He4 : e1 mod 4 = 0).
  { unfold e1, n. rewrite (pow4_S P). pose proof (N.div_mod Y 4 ltac:(clear;lia)) as D. rewrite HW, N.add_0_r in D.
    rewrite D. generalize (Y / 4). intro y4. generalize (p4 P). intro pP.
    replace (6 * (4 * pP) - 2 * (4 * y4)) with (4 * (6 * pP) - 4 * (2 * y4)) by (clear; lia).
    rewrite <- N.mul_sub_distr_l, N.mul_comm. apply N.Div0.mod_mul. }
  assert (Em : e1 mod p4 (S j) = (p4 (S j) - (2 * (Y mod p4 (S j))) mod p4 (S j)) mod p4 (S j)).
  { rewrite N.Div0.mul_mod_idemp_r. apply mod_neg; [pose proof (p4_pos (S j)) as Hp; clear - Hp; lia|].
    unfold e1. replace (6 * p4 n - 2 * Y + 2 * Y) with (6 * p4 n) by (clear - Hsz; lia).
    destruct (p4_div (S j) n Hjn) as [cc ->]. rewrite N.mul_assoc. apply N.Div0.mod_mul. }
  rewrite <- Em in We, De. rewrite <- lin3r20_jumpc.lowW_mod in We. rewrite (digit_mod e1 j (S j) (Nat.lt_succ_diag_r j)) in De.
  destruct (climb_ok n k0 j e1 Hk0 Hkj Hn Hs0 He4 De (okb_ok _ We) Hlo Hhi) as [Hok1 HC].
  destruct (dec_val n e1 He4 Hhi) as [Hh1 Ev1].
  assert (Hn' : NF (x :: v)) by exact HnJ.
  assert (HE : ESt n (x :: v) (valW (x :: v)))
    by (unfold ESt; split; [exact HokJ|]; split; [apply fzl_NF; exact HnJ|]; split; [exact HlJ|]; split; [unfold n; clear; lia|reflexivity]).
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite (nfrz_NF _ HnJ), ETv in Hpsi.
  assert (Epsi : (psi (FE (S P) tE) (valW (x :: v)) = psi (FE (S P) tE) rho - Z.of_N gbc)%Z).
  { fold n. clear - Hpsi EYv. lia. }
  apply (cert_exS P rho gbc c Yd x v HP Hr Hg Ed EY Hn' HokJ HlJ Epsi Hok0).
  assert (EG : gapsN (P - 1) ++ [6] = Gq (P - 1) :: Hq (P - 1)).
  { rewrite <- Hq_S. clear - HP. destruct P as [|P']; [exfalso; lia|].
    replace (S P' - 1)%nat with P' by lia. reflexivity. }
  rewrite EG.
  cbn [ChOK]. exists (hOf n e1), (lowW e1 n).
  split; [apply NF_lowW|]. split; [exact Hok1|]. split; [apply lowW_length|]. split; [exact Hh1|].
  pose proof (Forall_inv HnJ) as Hx. pose proof (Forall_inv_tail HnJ) as Hv. cbv beta in Hx.
  pose proof (lastb_le1 v (plo x) Hv (plo_le1 x Hx)) as Hk.
  pose proof (LpN_S (P - 1)) as HL1. replace (S (P - 1)) with P in HL1 by (clear - HP; lia). pose proof (LpN_pos (P - 1)) as HL0.
  split; [clear - Hk HL1 HL0; lia|].
  split; [|replace (n - 2)%nat with (P - 1)%nat in HC by (unfold n; clear; lia); exact HC].
  rewrite (nfrz_NF _ (NF_fK v (plo x))).
  pose proof (Tv_fK v (plo x) (plo_le1 x Hx) Hv) as T1. pose proof (Tv_rp v (plo x) Hv (plo_le1 x Hx)) as T2.
  pose proof (tdg_pl x Hx) as T3. cbn [Tv] in ETv. cbn [length] in HlJ.
  assert (Lv : length v = P) by (unfold n in HlJ; clear - HlJ; lia). rewrite Lv in T2, ETv. fold n in T2, ETv.
  pose proof (LpN_q P) as HLq. fold n in HLq.
  unfold hvO in Ev1 |- *. change (S P) with n. rewrite (pow4_S n) in Ev1 |- *.
  assert (Ee1 : e1 = 6 * p4 n - 2 * Y) by reflexivity.
  set (Q := p4 n) in *. set (k := lastb (plo x) v) in *.
  assert (Ek : k = O \/ k = 1%nat) by (clear - Hk; lia).
  clearbody e1. clear - T1 T2 T3 ETv HLq Ev1 Hsz Ek Hx Hh1 Ee1.
  destruct x; cbn in Hx; try discriminate; cbn [phi_ plo tdg N.of_nat] in *;
    destruct Ek as [Ek|Ek]; rewrite Ek in *; cbn [N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Theorem cert_num P rho gbc c Yd Y k0 j :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 1 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> winB (S P) k0 j (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8. destruct (cert_numS P rho gbc c Yd Y k0 j H1 H2 H3 H4 H5 H6 H7 H8) as (ct & sf & inc & E & L & _).
  exists ct, sf, inc. split; assumption.
Qed.
Definition debc (P : nat) : nat := match dsweep (VplN (S P)) tE with Some (_, _, c) => c | None => O end.
Definition debB (P : nat) : bool :=
  match dsweep (VplN (S P)) tE with
  | Some (Yd, tE, c) => rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2)))
  | _ => false end.
Lemma debB_spec P : debB P = true -> exists Yd, dsweep (VplN (S P)) tE = Some (Yd, tE, debc P) /\
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true.
Proof.
  unfold debB, debc. destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c0]|]; try discriminate.
  intro H. exists Yd. split; [reflexivity | exact H].
Qed.
