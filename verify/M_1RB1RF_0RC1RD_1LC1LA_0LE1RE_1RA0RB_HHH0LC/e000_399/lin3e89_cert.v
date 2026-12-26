From L3 Require lin3e16_turn lin3e19_cycle lin3e1b_fastphi2 lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3r20_jumpc lin3e0_fastphi lin3e16_child lin3e19_land lin3e19_head lin3e19_step lin3e19_chain lin3e19_can lin3e19_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem chain_exS Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf hf u, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (P + length Hs + 2) /\ NF u /\
                    OSt (P + length Hs + 2) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  induction Hs as [|H Hs IH]; intros P h wb s G HS HC.
  - destruct HC as (-> & u & Hu & ->).
    destruct (finalb_ex P s h u HS Hu) as [F HSf].
    destruct (OSt_facts _ _ _ _ HSf) as (Hsf & _).
    exists (@nil step), (1, 2%nat, 3%nat, S (S P), valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h),
      (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h), h, u.
    cbn [length chainb]. replace (P + 0 + 2)%nat with (S (S P)) by lia.
    split; [exact F|]. split; [exact Hsf|]. split; [exact Hu | exact HSf].
  - destruct HC as (h' & w' & Hn & Hok & Hl & Hh & HG & E & HC').
    destruct (stepb_ex P s h wb G H h' w' HS Hn Hok Hl Hh HG E) as [St HS2].
    destruct (IH _ _ _ _ _ HS2 HC') as (cs & fin & sf & hf & u & Ec & Hsf & Hu & HOf).
    exists ((s - (valW w' + offO P h'), 2%nat, 0%nat, S P, valW (w' ++ [pDp]) + offO (S P) h') :: cs), fin, sf, hf, u.
    cbn [length chainb]. rewrite St.
    replace (P + S (length Hs) + 2)%nat with (S P + length Hs + 2)%nat by lia.
    split; [exact Ec|]. split; [exact Hsf|]. split; [exact Hu | exact HOf].
Qed.
Theorem cert_exS P rho gbc c Yd x v :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 1 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF (x :: v) -> okW (x :: v) -> length (x :: v) = S P ->
  (psi (FE (S P) tE) (valW (x :: v)) = psi (FE (S P) tE) rho - Z.of_N gbc)%Z ->
  okW (rpf fK (plo x) v) ->
  ChOK (S P) (N.of_nat (phi_ x)) (rpf fK (plo x) v) (6 * LpN P - 4 * N.of_nat (lastb (plo x) v)) (gapsN (P - 1) ++ [6]) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3) /\
  exists hf u, NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HP Hr Hg Ed EY Hn Hok Hl Epsi Hok0 HC.
  set (wJ := x :: v) in *. set (W0 := rpf fK (plo x) v) in *. set (k := lastb (plo x) v) in *.
  set (h0 := N.of_nat (phi_ x)) in *.
  assert (HE : ESt (S P) wJ (valW wJ))
    by (unfold ESt; split; [exact Hok|]; split; [apply fzl_NF; exact Hn|]; split; [exact Hl|]; split; [lia|reflexivity]).
  destruct (ESt_facts _ _ _ HE) as (Hr' & Hphi & _).
  destruct (land (FE (S P) tE) rho (valW wJ) gbc (or_introl eq_refl) Hr Hr' Hg Epsi) as [Hle Hu].
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (Hl0 : length W0 = S P) by (unfold W0; rewrite rpf_length; unfold wJ in Hl; cbn [length] in Hl; lia).
  pose proof (OSt_NF (S P) h0 W0 (NF_fK v (plo x)) Hok0 Hl0 ltac:(lia) Hh0) as HS0.
  destruct (OSt_facts _ _ _ _ HS0) as (_ & _ & _ & _ & _ & Hphi0 & _).
  destruct (chain_exS _ _ _ _ _ _ HS0 HC) as (cs & fin & sf & hf & u & Ec & Hsf & HuN & HOf).
  rewrite length_app, gapsN_len in Ec, Hsf, HOf. cbn [length] in Ec, Hsf, HOf.
  replace (S P + (P - 1 + 1) + 2)%nat with (2 * P + 3)%nat in Ec, Hsf, HOf by lia.
  destruct (head_round x v Hn) as (_ & Hit & Hk). fold k W0 in Hit, Hk. change (x :: v) with wJ in Hit.
  exists (rho - valW wJ, 0%nat, k, S P, valW W0 + offO (S P) h0, cs, fin), sf, (incOf cs fin k (rho - valW wJ)).
  split; [|split; [exact Hsf | exists hf, u; split; assumption]].
  unfold childChk.
  assert (B1 : (Nat.leb 2 P && (rho - valW wJ <=? rho) && (rho <=? LpN (S P) - 1) && Nat.leb 0 3 &&
                (usedFN (FE (S P) tE) rho (rho - valW wJ) + N.of_nat 0 =? gbc))%bool = true).
  { rewrite Hu. repeat (apply andb_true_intro; split); try reflexivity;
      [apply Nat.leb_le; lia | apply N.leb_le; lia | apply N.leb_le; lia | apply N.eqb_eq; cbn; lia]. }
  rewrite B1, Ed, EY. replace (rho - (rho - valW wJ)) with (valW wJ) by lia.
  rewrite Hphi. change (enc (2 :: dg wJ ++ [0])%nat) with (Tp :: T1 :: enc (dg wJ ++ [0])%nat).
  assert (Eps : exists s K, lin3s_frame.psweep [3%nat] (enc (dg wJ ++ [0])%nat) = Some (2 :: s :: K)%nat).
  { rewrite psweep_01 by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
    rewrite stk_snoc. unfold wJ. cbn [dg]. rewrite pdig_hl. cbn [app].
    change (phi_ x :: plo x :: dg v) with ([phi_ x] ++ (plo x :: dg v)).
    destruct (stk ([phi_ x] ++ plo x :: dg v)) as [|s K] eqn:E.
    - unfold stk in E. rewrite map_app, rev_app_distr in E. cbn [map rev] in E.
      apply app_eq_nil in E as [_ E]. discriminate.
    - exists s, (K ++ [3%nat]). reflexivity. }
  destruct Eps as (s & K & Eps). rewrite Eps.
  destruct (resume0 wJ s K Hn Eps) as [HF Ew]. rewrite (forallb_le2 _ HF), Ew, Hit.
  rewrite Hphi0. unfold h0. rewrite Nat2N.id. cbn [app]. rewrite rts_eqb_refl.
  assert (B2 : (N.of_nat (4 * k) <=? 6 * LpN P) = true).
  { apply N.leb_le. pose proof (LpN_pos P). lia. }
  rewrite B2. cbn [andb].
  replace (6 * LpN P - N.of_nat (4 * k)) with (6 * LpN P - 4 * N.of_nat k) by lia.
  fold h0. rewrite Ec. reflexivity.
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
  assert (Hpj : p4 k0 <= p4 j) by (apply N.pow_le_mono_r; [lia | clear - Hkj; lia]).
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
  { unfold e1, n. rewrite (pow4_S P). pose proof (N.div_mod Y 4 ltac:(lia)) as D. rewrite HW, N.add_0_r in D.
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
Theorem e19_certS P0 c1 kp kc k0 j Wa rhoa na Wb rhob nb : (2 <= P0)%nat -> debB P0 = true ->
  lin3e16_turn.Chunk P0 kp kc Wa rhoa na -> lin3e16_turn.Chunk P0 kp kc Wb rhob nb ->
  (Z.of_nat rhob = 16 * Z.of_nat rhoa + c1)%Z ->
  (0 <= lin3e19_cycle.qY P0 c1 kp kc rhoa)%Z -> (lin3e19_cycle.qY P0 c1 kp kc rhoa <= 5 * 4 ^ Z.of_nat (S P0))%Z ->
  winB (S P0) k0 j (Z.to_N (lin3e19_cycle.qY P0 c1 kp kc rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  exists ct sf inc, lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some ((2 * P0 + 3)%nat, sf, 4%nat, inc, debc P0) /\
                    (sf <= 2 * LpN (2 * P0 + 3))%N /\
                    exists hf u, NF u /\ OSt (2 * P0 + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HP0 Hdeb Ha Hb Erb Hq0 Hq5 HWn.
  assert (EY : (2 * (psi (FE (S P0) tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat (S P0) + 8)) =
                lin3e19_cycle.qY P0 c1 kp kc rhoa)%Z).
  { destruct Ha as (_ & _ & Ena & _). destruct Hb as (_ & _ & _ & Ekc).
    rewrite psiE_cells, Ekc, !nat_N_Z. unfold lin3e19_cycle.qY. lia. }
  destruct Hb as (_ & Hrb & _ & _).
  destruct (debB_spec P0 Hdeb) as (Yd & Ed & EYd).
  set (Yz := (psi (FE (S P0) tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat (S P0) + 8))%Z) in *.
  assert (Eq2 : (lin3e19_cycle.qY P0 c1 kp kc rhoa / 2 = Yz)%Z) by (rewrite <- EY, Z.mul_comm; apply Z.div_mul; lia).
  rewrite Eq2 in HWn.
  assert (HY0 : (0 <= Yz)%Z) by lia.
  apply (cert_numS P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) (debc P0) Yd (Z.to_N Yz) k0 j HP0); try assumption.
  - rewrite LpN_eq. clear - Hrb. lia.
  - clear. lia.
  - rewrite Z2N.id by exact HY0. reflexivity.
  - apply N2Z.inj_le. rewrite !N2Z.inj_mul, Z2N.id, N2Z.inj_pow, nat_N_Z by exact HY0. change (Z.of_N 2) with 2%Z.
    change (Z.of_N 5) with 5%Z. change (Z.of_N 4) with 4%Z. clear - EY Hq5. lia.
Qed.
