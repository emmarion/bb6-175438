From L3 Require lin3e1b_fastphi2 lin3r4_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e19_land lin3e19_head lin3e19_step lin3e19_can lin3e19_cert lin3e28_head lin3e28_step lin3e28_crit lin3e28_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Ltac gen4 := repeat match goal with
  | |- context [4 ^ ?k] => let X := fresh "X" in set (X := 4 ^ k) in *; clearbody X
  | H : context [4 ^ ?k] |- _ => let X := fresh "X" in set (X := 4 ^ k) in *; clearbody X
  end.
Lemma p4_le_Lp P : p4 P <= LpN P.
Proof. pose proof (LpN_q P) as H. rewrite (pow4_S P) in H. pose proof (p4_pos P). lia. Qed.
Theorem tail_num P k0 j Y : let n := S P in let M := p4 (S j) in let y := Y mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  Y mod 2 = 1 -> 2 * Y <= 5 * p4 n ->
  crB4 n j ea' = true -> crB n j eb' = true ->
  forall s0 h0 W0 G, OSt n h0 W0 s0 -> 1 <= G -> 6 * p4 n + G + 4 * nfrz W0 = Tv W0 + hvO n h0 + 2 * Y + 2 ->
  exists cs fin sf, chainb n s0 G (gapsN (P - 1) ++ [6]) cs fin = Some ((2 * P + 3)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (2 * P + 3).
Proof.
  intros n M y ea' eb' Hk0 Hkj Hn Hsz Hodd Hsize Ha Hb s0 h0 W0 G HS HG EV.
  destruct (crB4_spec _ _ _ Ha) as [Hwa Hca]. destruct (crB_spec _ _ _ Hb) as [Hwb Hcb].
  assert (HM : M <> 0) by (unfold M; pose proof (p4_pos (S j)); lia).
  assert (Hn3 : (j + 4 <= n)%nat) by (clear - Hn Hk0 Hkj; lia).
  assert (Epn : p4 n = 4 * p4 (n - 1)).
  { replace n with (S (n - 1)) at 1 by (clear - Hn3; lia). apply pow4_S. }
  assert (Hq1 : 4 <= p4 (n - 1)).
  { replace (n - 1)%nat with (S (n - 2)) by (clear - Hn3; lia). rewrite pow4_S. pose proof (p4_pos (n - 2)) as Hp. revert Hp. generalize (p4 (n - 2)). clear. intros. lia. }
  set (ea := 6 * p4 n - 2 * Y - 2).
  assert (Eea : ea + 2 * Y + 2 = 6 * p4 n) by (unfold ea; clear - Hsize Epn Hq1; gen4; lia).
  assert (Hlo : p4 (n - 1) <= ea) by (clear - Eea Hsize Epn Hq1; gen4; lia).
  assert (Hhi : ea < 2 * p4 (S n)) by (rewrite (pow4_S n); clear - Eea Epn Hq1; gen4; lia).
  assert (He4 : ea mod 4 = 0).
  { pose proof (N.div_mod Y 2 ltac:(lia)) as DY. rewrite Hodd in DY.
    assert (E : ea = 4 * (6 * p4 (n - 1)) - 4 * (Y / 2 + 1)) by (clear - Eea Epn DY; gen4; lia).
    rewrite E. apply sub_mod4. clear - Eea Epn DY. gen4. lia. }
  destruct (p4_div (S j) n ltac:(clear - Hn3; lia)) as [cn Ecn].
  destruct (p4_div (S j) (n - 1) ltac:(clear - Hn3; lia)) as [cm Ecm]. fold M in Ecn, Ecm.
  assert (Em : ea mod M = ea').
  { unfold ea', y. rewrite <- (N.Div0.add_mod_idemp_l (2 * (Y mod M))), N.Div0.mul_mod_idemp_r, N.Div0.add_mod_idemp_l.
    apply mod_neg; [exact HM|].
    replace (ea + (2 * Y + 2)) with (6 * p4 n) by (clear - Eea; gen4; lia). rewrite Ecn, N.mul_assoc. apply N.Div0.mod_mul. }
  set (eb := 4 * ea + 8 - 2 * p4 (n - 1)).
  assert (Emb : eb mod M = eb').
  { unfold eb', eb. rewrite <- Em.
    rewrite <- (N.Div0.add_mod_idemp_l (4 * (ea mod M))), N.Div0.mul_mod_idemp_r, N.Div0.add_mod_idemp_l.
    rewrite Ecm. rewrite Ecm in Hlo.
    rewrite <- (N.Div0.mod_add (4 * ea + 8 - 2 * (cm * M)) (2 * cm) M).
    f_equal. clear - Hlo. gen4. lia. }
  rewrite <- Em in Hwa, Hca. rewrite <- Emb in Hwb, Hcb.
  unfold M in Hwa, Hwb, Hca, Hcb. rewrite <- lin3r20_jumpc.lowW_mod in Hwa, Hwb, Hca, Hcb.
  apply (tail_ex P k0 j ea Hk0 Hkj Hn Hsz He4 Hlo Hhi Hwa Hca Hwb Hcb s0 h0 W0 G HS HG).
  clearbody ea. change (hvO (S P) h0) with (hvO n h0). clear - EV Eea. gen4. lia.
Qed.
Definition head1B (k : nat) (w : list ps) (cmax : N) : bool :=
  match w with
  | y :: v2 =>
    match rndK k (rpf f0 (plo y) v2) with
    | Some (z :: r, c) => (Tv (z :: r) + cmax + 7 <=? 4 ^ N.of_nat (S (S (length r)))) && okb (z :: r) && forallb nfz (z :: r)
                          && Nat.eqb (length r) (length v2)
                          && (Tv (z :: r) + N.of_nat c =? Tv (rpf f0 (plo y) v2)) && (N.of_nat c <=? cmax)
    | _ => false
    end
  | [] => false
  end.
Lemma odd_of_mod4 Y r : Y mod 4 = r -> r mod 2 = 1 -> Y mod 2 = 1.
Proof.
  intros H Hr. pose proof (N.div_mod Y 4 ltac:(lia)) as D. rewrite H in D.
  rewrite D. replace (4 * (Y / 4) + r) with (r + (2 * (Y / 4)) * 2) by lia. rewrite N.Div0.mod_add. exact Hr.
Qed.
Theorem cert_num1 P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> Y mod 4 = 3 ->
  let M := p4 (S j) in let y := Y mod M in let yl := (y + 1) mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= S P)%nat -> 8 * N.of_nat (S P) + 7 <= p4 k0 ->
  crB4 (S P) j ea' = true -> crB (S P) j eb' = true -> crB4 (S P) j yl = true ->
  head1B k (lowW yl j) (8 * N.of_nat (S P)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY EYv Hsz Hmod M y yl ea' eb' Hk0 Hkj Hn Hs0 Ha Hb Hy HB.
  destruct (crB4_spec _ _ _ Hy) as [WY CY].
  set (n := S P) in *.
  assert (Hodd : Y mod 2 = 1) by (apply (odd_of_mod4 Y 3 Hmod); reflexivity).
  assert (Hpj : p4 k0 <= p4 j) by (apply N.pow_le_mono_r; [lia | clear - Hkj; lia]).
  assert (Hs4 : 4 * N.of_nat n + 7 <= p4 j) by (clear - Hs0 Hpj; gen4; lia).
  assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia). assert (Hjn : (S j <= n)%nat) by (clear - Hn Hk0; lia).
  set (Yl := Y + 1).
  assert (Eyl : Yl mod M = yl) by (unfold yl, y, Yl; rewrite N.Div0.add_mod_idemp_l; reflexivity).
  rewrite <- Eyl in CY, WY, HB. unfold M in CY, WY, HB. rewrite <- lin3r20_jumpc.lowW_mod in WY, HB, CY.
  assert (Yl4 : Yl mod 4 = 0).
  { unfold Yl. pose proof (N.div_mod Y 4 ltac:(lia)) as D. rewrite Hmod in D. rewrite D.
    replace (4 * (Y / 4) + 3 + 1) with ((Y / 4 + 1) * 4) by lia. apply N.Div0.mod_mul. }
  assert (HYlt : Yl < p4 (S n)).
  { unfold Yl. rewrite (pow4_S n). pose proof (p4_pos n) as Hp. clear - Hsz Hp. gen4. lia. }
  assert (ETv : Tv (lowW Yl n) = Yl).
  { pose proof (Tv_lowW Yl n) as E. rewrite Yl4, N.add_0_r, (N.mod_small _ _ HYlt) in E. exact E. }
  assert (Hjn' : (j <= n)%nat) by (clear - Hjn; lia).
  pose proof (okW_win Yl n j Hjn' WY CY) as HokJ.
  pose proof (NF_lowW Yl n) as HnJ. pose proof (lowW_length Yl n) as HlJ.
  destruct (lowW_hi (n - j) j Yl) as [u Eu]. replace (n - j + j)%nat with n in Eu by (clear - Hjn; lia).
  assert (Lu : length u = (n - j)%nat).
  { pose proof (f_equal (@length ps) Eu) as L. rewrite length_app, !lowW_length in L. clear - L Hjn. lia. }
  destruct u as [|x u]; [cbn [length] in Lu; clear - Lu Hjn; lia|].
  destruct j as [|m]; [clear - Hj1; lia|]. rewrite lowW_S in Eu, HB.
  set (y0 := pairOf ((Yl / p4 (S m)) mod 4)) in *. set (v2 := lowW Yl m) in *.
  cbn [head1B] in HB.
  destruct (rndK k (rpf f0 (plo y0) v2)) as [[[|z r] c0]|] eqn:EK; try discriminate.
  apply andb_prop in HB as [HB Hc]. apply andb_prop in HB as [HB HTv]. apply andb_prop in HB as [HB Hlen].
  apply andb_prop in HB as [HB Hnfz]. apply andb_prop in HB as [Hz Hokb].
  apply N.leb_le in Hc, Hz. apply N.eqb_eq in HTv. apply Nat.eqb_eq in Hlen.
  rewrite Eu in ETv, HokJ, HnJ, HlJ. cbn [app] in ETv, HokJ, HnJ, HlJ.
  set (v := u ++ y0 :: v2) in *.
  pose proof (Forall_inv HnJ) as Hx. pose proof (Forall_inv_tail HnJ) as Hv. cbv beta in Hx.
  assert (Esp : rpf f0 (plo x) v = rpu (plo x) (u ++ [y0]) ++ rpf f0 (plo y0) v2).
  { unfold v. replace (u ++ y0 :: v2) with ((u ++ [y0]) ++ v2) by (rewrite <- app_assoc; reflexivity).
    rewrite rpf_app, lastb_snoc. reflexivity. }
  set (W0 := rpu (plo x) (u ++ [y0]) ++ z :: r).
  assert (HK : rndK k (rpf f0 (plo x) v) = Some (W0, c0)).
  { rewrite Esp. apply rndK_app; [apply NF_rpu | exact EK]. }
  assert (Hzr : NF (z :: r)).
  { unfold NF. apply Forall_forall. rewrite forallb_forall in Hnfz. exact Hnfz. }
  assert (HnW : NF W0) by (apply NF_app; split; [apply NF_rpu | exact Hzr]).
  assert (Lv2 : length v2 = m) by apply lowW_length.
  assert (LW : length W0 = n).
  { unfold W0. rewrite length_app, rpu_length, length_app. cbn [length] in Lu |- *. clear - Lu Hlen Lv2 Hjn. lia. }
  assert (HokW : okW W0).
  { apply okW_crit2; [apply NF_rpu | exact (okb_ok _ Hokb) |].
    pose proof (sD_NF_bnd _ HnW) as B. fold W0. rewrite LW in B. cbn [length]. fold n in Hz. clear - B Hz. gen4. lia. }
  set (h0 := N.of_nat (phi_ x)).
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (Hc8 : N.of_nat (2 + c0) + 5 <= LpN P).
  { pose proof (p4_le_Lp P) as HL. assert (Hkp : p4 k0 <= p4 P) by (apply N.pow_le_mono_r; [lia | clear - Hn Hk0; lia]).
    clear - HL Hkp Hs0 Hc. gen4. lia. }
  apply (cert_exG P rho gbc c Yd 1 (S k) (2 + c0) (x :: v) h0 W0 HP Hr); try assumption.
  - clear; lia.
  - cbn. clear - Hg. lia.
  - assert (HE : ESt n (x :: v) (valW (x :: v)))
      by (unfold ESt; split; [exact HokJ|]; split; [apply fzl_NF; exact HnJ|]; split; [exact HlJ|]; split; [unfold n; clear; lia|reflexivity]).
    destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite (nfrz_NF _ HnJ), ETv in Hpsi.
    fold n. unfold Yl in Hpsi. clear - Hpsi EYv Hg. lia.
  - intros s K Hps. rewrite (resume1 _ s K HnJ Hps). unfold h0. rewrite Nat2N.id.
    exact (head1 x v k W0 c0 HnJ HK).
  - apply fzl_NF. exact HnW.
  - apply valW_NF_pos; [exact HnW|]. intro E. rewrite E in LW. cbn in LW. unfold n in LW. discriminate.
  - clear - Hc8. lia.
  - assert (HS0 : OSt n h0 W0 (valW W0 + offO n h0)) by (apply OSt_NF; try assumption; unfold n; clear; lia).
    apply (tail_num P k0 (S m) Y Hk0 Hkj Hn Hs0 Hodd Hsz Ha Hb _ h0 W0 _ HS0); [clear - Hc8; lia|].
    fold n. rewrite (nfrz_NF _ HnW).
    assert (ET0 : Tv W0 + N.of_nat c0 = Tv (rpf f0 (plo x) v)).
    { rewrite Esp. unfold W0. rewrite !Tv_app, rpf_length. cbn [length]. rewrite Hlen. clear - HTv. lia. }
    pose proof (Tv_rp v (plo x) Hv (plo_le1 x Hx)) as T2. pose proof (tdg_pl x Hx) as T3.
    cbn [Tv] in ETv. cbn [length] in HlJ.
    assert (Lv : length v = P) by (unfold n in HlJ; clear - HlJ; lia). rewrite Lv in T2, ETv. fold n in T2, ETv.
    pose proof (LpN_q P) as HLq. fold n in HLq.
    unfold hvO. rewrite (pow4_S n).
    assert (EYl : Yl = Y + 1) by reflexivity.
    set (Q := p4 n) in *. clearbody Q Yl.
    clear - ET0 T2 T3 ETv HLq EYl Hx Hh0 Hc8 Hsz. unfold h0 in *.
    destruct x; cbn in Hx; try discriminate; cbn [phi_ plo tdg N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Lemma lowW_split e a k : lowW e (a + k) = lowW (4 * (e / p4 (S k))) a ++ lowW e k.
Proof.
  induction a as [|a IH]; [reflexivity|]. cbn [Nat.add]. rewrite !lowW_S, IH. cbn [app]. f_equal. f_equal. f_equal.
  rewrite (pow4_S a), N.Div0.div_mul_cancel_l by lia.
  rewrite N.Div0.div_div. f_equal. rewrite <- p4_add. f_equal. lia.
Qed.
Lemma mod_pred Y M : M <> 0 -> 1 <= Y mod M -> (Y - 1) mod M = Y mod M - 1.
Proof.
  intros HM H1. pose proof (N.div_mod Y M HM) as DM. pose proof (N.mod_lt Y M HM) as LM.
  replace (Y - 1) with (Y mod M - 1 + (Y / M) * M) by lia. rewrite N.Div0.mod_add. apply N.mod_small. lia.
Qed.
Lemma m189 Y : Y mod 256 = 189 ->
  Y mod 4 = 1 /\ (Y + 3) mod 4 = 0 /\ (Y - 1) mod 4 = 0 /\ (Y + 3) / 256 = (Y - 1) / 256 /\
  (Y + 3) mod 256 = 192 /\ (Y - 1) mod 256 = 188 /\ Y - 1 + 1 = Y.
Proof.
  intro H. pose proof (N.div_mod Y 256 ltac:(lia)) as D. rewrite H in D. set (t := Y / 256) in *. clearbody t. subst Y.
  replace (256 * t + 189) with (1 + (64 * t + 47) * 4) at 1 by lia.
  replace (256 * t + 189 + 3) with ((64 * t + 48) * 4) at 1 by lia.
  replace (256 * t + 189 - 1) with ((64 * t + 47) * 4) at 1 by lia.
  replace (256 * t + 189 + 3) with (192 + t * 256) by lia.
  replace (256 * t + 189 - 1) with (188 + t * 256) by lia.
  rewrite !N.Div0.mod_add, !N.Div0.mod_mul, !N.div_add by lia. repeat split. lia.
Qed.
Definition w3B (cmax : N) (w : list ps) : bool :=
  match w with
  | y0 :: v2 => let R := rpu (plo y0) v2 ++ [pDp] in okb R && (Tv R + cmax + 7 <=? 4 ^ N.of_nat (S (length R)))
  | [] => false
  end.
Lemma rpu_app v1 : forall b v2, rpu b (v1 ++ v2) = rpu b v1 ++ rpu (lastb b v1) v2.
Proof. induction v1 as [|y v1 IH]; intros b v2; [reflexivity|]. cbn [app rpu lastb]. rewrite IH. reflexivity. Qed.
Theorem cert_num3 P rho gbc c Yd Y k0 j :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> Y mod 256 = 189 -> (3 <= j)%nat ->
  let M := p4 (S j) in let y := Y mod M in let yl := (y + 3) mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= S P)%nat -> 8 * N.of_nat (S P) + 7 <= p4 k0 ->
  crB4 (S P) j ea' = true -> crB (S P) j eb' = true -> crB4 (S P) j yl = true ->
  w3B (4 * N.of_nat (S P)) (lowW (y - 1) j) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY EYv Hsz Hmod Hj3 M y yl ea' eb' Hk0 Hkj Hn Hs0 Ha Hb Hy HB.
  destruct (crB4_spec _ _ _ Hy) as [WY CY].
  set (n := S P) in *.
  destruct (m189 Y Hmod) as (Hmod4 & Yl4 & Ys4 & Edq & El3n & Es3n & EYs).
  assert (Hodd : Y mod 2 = 1) by (apply (odd_of_mod4 Y 1 Hmod4); reflexivity).
  assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia). assert (Hjn : (S j <= n)%nat) by (clear - Hn Hk0; lia).
  assert (HM : M <> 0) by (unfold M; pose proof (p4_pos (S j)); lia).
  set (Yl := Y + 3). set (Ys := Y - 1).
  assert (Eyl : Yl mod M = yl) by (unfold yl, y, Yl; rewrite N.Div0.add_mod_idemp_l; reflexivity).
  assert (Eys : Ys mod M = y - 1).
  { unfold Ys, y. apply mod_pred; [exact HM|].
    pose proof (mod4_low Y j) as E4. fold M in E4. rewrite Hmod4 in E4.
    destruct (N.eq_dec (Y mod M) 0) as [E0|E0]; [rewrite E0 in E4; change (0 mod 4) with 0 in E4; discriminate|].
    revert E0. generalize (Y mod M). clear. intros. lia. }
  rewrite <- Eyl in CY, WY. rewrite <- Eys in HB. unfold M in CY, WY, HB. rewrite <- lin3r20_jumpc.lowW_mod in WY, CY, HB.
  assert (HYlt : Yl < p4 (S n)).
  { unfold Yl. rewrite (pow4_S n). pose proof (p4_pos n) as Hp.
    assert (H16 : 16 <= p4 n).
    { replace n with (S (S (n - 2))) by (unfold n; clear - HP; lia). rewrite !pow4_S. pose proof (p4_pos (n - 2)) as Hq.
      revert Hq. generalize (p4 (n - 2)). clear. intros. lia. }
    clear - Hsz H16. gen4. lia. }
  assert (HYslt : Ys < p4 (S n)) by (unfold Ys, Yl in *; clear - HYlt; gen4; lia).
  fold Yl in Yl4. fold Ys in Ys4.
  assert (ETv : Tv (lowW Yl n) = Yl).
  { pose proof (Tv_lowW Yl n) as E. rewrite Yl4, N.add_0_r, (N.mod_small _ _ HYlt) in E. exact E. }
  assert (ETs : Tv (lowW Ys n) = Ys).
  { pose proof (Tv_lowW Ys n) as E. rewrite Ys4, N.add_0_r, (N.mod_small _ _ HYslt) in E. exact E. }
  assert (Hjn' : (j <= n)%nat) by (clear - Hjn; lia).
  pose proof (okW_win Yl n j Hjn' WY CY) as HokJ.
  change 256 with (p4 4) in Edq. fold Yl Ys in Edq.
  assert (El3 : lowW Yl 3 = [pA; pD; pD]).
  { rewrite lin3r20_jumpc.lowW_mod. change (4 ^ N.of_nat 4) with 256. unfold Yl. rewrite El3n. reflexivity. }
  assert (Es3 : lowW Ys 3 = [pB; pA; pA]).
  { rewrite lin3r20_jumpc.lowW_mod. change (4 ^ N.of_nat 4) with 256. unfold Ys. rewrite Es3n. reflexivity. }
  pose proof (lowW_split Yl (n - 3) 3) as SL. pose proof (lowW_split Ys (n - 3) 3) as SS.
  replace (n - 3 + 3)%nat with n in SL, SS by (clear - Hjn Hj3; lia).
  rewrite Edq, El3 in SL. rewrite Es3 in SS.
  set (uu := lowW (4 * (Ys / p4 4)) (n - 3)) in *.
  assert (Luu : length uu = (n - 3)%nat) by apply lowW_length.
  pose proof (NF_lowW (4 * (Ys / p4 4)) (n - 3)) as Huu. fold uu in Huu.
  destruct uu as [|x vu]; [cbn [length] in Luu; clear - Luu Hjn Hj3; lia|].
  pose proof (Forall_inv Huu) as Hx. pose proof (Forall_inv_tail Huu) as Hvu. cbv beta in Hx.
  pose proof (NF_lowW Yl n) as HnJ. pose proof (lowW_length Yl n) as HlJ.
  rewrite SL in ETv, HokJ, HnJ, HlJ. rewrite SS in ETs. cbn [app] in ETv, HokJ, HnJ, HlJ, ETs.
  set (v' := vu ++ [pB; pA; pA]) in *.
  assert (Hv' : NF v') by (apply NF_app; split; [exact Hvu | repeat constructor]).
  assert (Elb : lastb (plo x) v' = O).
  { unfold v'. replace (vu ++ [pB; pA; pA]) with ((vu ++ [pB; pA]) ++ [pA]) by (rewrite <- app_assoc; reflexivity).
    apply lastb_snoc. }
  set (W0 := rpf f2 (plo x) v').
  assert (EW0 : W0 = rpu (plo x) v' ++ [pDp]) by (unfold W0; rewrite rpf_split, Elb; reflexivity).
  assert (Lv' : length v' = P).
  { cbn [length] in HlJ. rewrite length_app in HlJ. unfold v'. rewrite length_app. cbn [length] in HlJ |- *.
    unfold n in HlJ. clear - HlJ. lia. }
  assert (LW : length W0 = n) by (unfold W0; rewrite rpf_length, Lv'; reflexivity).
  assert (HokW : okW W0).
  { destruct (lowW_hi (n - j) j Ys) as [u Eu]. replace (n - j + j)%nat with n in Eu by (clear - Hjn; lia).
    assert (Lu : length u = (n - j)%nat).
    { pose proof (f_equal (@length ps) Eu) as L. rewrite length_app, !lowW_length in L. clear - L Hjn. lia. }
    destruct u as [|x' u]; [cbn [length] in Lu; clear - Lu Hjn; lia|].
    clear Ha Hb Hy CY WY. destruct j as [|m]; [clear - Hj1; lia|]. rewrite lowW_S in Eu, HB.
    set (y0 := pairOf ((Ys / p4 (S m)) mod 4)) in *. set (v2 := lowW Ys m) in *.
    cbn [w3B] in HB. cbv zeta in HB. apply andb_prop in HB as [Hokb Htv]. apply N.leb_le in Htv.
    rewrite SS in Eu. cbn [app] in Eu. injection Eu as Ex Ev'. subst x'. fold v' in Ev'.
    assert (Esp : rpu (plo x) v' = rpu (plo x) (u ++ [y0]) ++ rpu (plo y0) v2).
    { rewrite Ev'. replace (u ++ y0 :: v2) with ((u ++ [y0]) ++ v2) by (rewrite <- app_assoc; reflexivity).
      rewrite rpu_app, lastb_snoc. reflexivity. }
    rewrite EW0, Esp, <- app_assoc. apply okW_crit2; [apply NF_rpu | exact (okb_ok _ Hokb) |].
    pose proof (sD_NF_bnd _ (NF_rpu v' (plo x))) as B. rewrite rpu_length, Lv', Esp in B.
    rewrite app_assoc, sD_app. cbn [sD dlt].
    fold n in Htv. unfold n in Htv. clear - B Htv. gen4. lia. }
  set (h0 := N.of_nat (phi_ x)).
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (HL16 : 16 <= LpN P).
  { pose proof (p4_le_Lp P) as HL. assert (Hkp : p4 2 <= p4 P) by (apply N.pow_le_mono_r; [lia | clear - HP; lia]).
    change (p4 2) with 16 in Hkp. clear - HL Hkp. gen4. lia. }
  assert (HfW : fzl W0 = true) by (rewrite EW0; apply fzl_Dp; apply NF_rpu).
  assert (HvW : 1 <= valW W0).
  { rewrite EW0. pose proof (lin3r4_law.valW_app_ge (rpu (plo x) v') [pDp] (NF_rpu _ _)) as B.
    rewrite rpu_length, Lv' in B. clear - B HP. lia. }
  set (wJ := x :: vu ++ [pA; pD; pD]) in *.
  apply (cert_exG P rho gbc c Yd 3 2 6 wJ h0 W0 HP Hr); try assumption.
  - clear; lia.
  - assert (HE : ESt n wJ (valW wJ))
      by (unfold ESt; split; [exact HokJ|]; split; [apply fzl_NF; exact HnJ|]; split; [exact HlJ|]; split; [unfold n; clear; lia|reflexivity]).
    destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite (nfrz_NF _ HnJ), ETv in Hpsi.
    fold n. unfold Yl in Hpsi. clear - Hpsi EYv Hg. lia.
  - intros s K Hps.
    assert (EwJ : wJ = (x :: vu ++ [pA; pD]) ++ [pD]).
    { unfold wJ. cbn [app]. rewrite <- app_assoc. reflexivity. }
    assert (HnJ2 : NF ((x :: vu ++ [pA; pD]) ++ [pD])) by (rewrite <- EwJ; exact HnJ).
    rewrite EwJ in Hps. rewrite (resume3 _ pD s K HnJ2 Hps). unfold h0. rewrite Nat2N.id.
    exact (head3 x vu Huu).
  - change (N.of_nat 6) with 6. clear - HL16. lia.
  - assert (HS0 : OSt n h0 W0 (valW W0 + offO n h0)).
    { unfold OSt. repeat split; try assumption. unfold n. clear. lia. }
    apply (tail_num P k0 j Y Hk0 Hkj Hn Hs0 Hodd Hsz Ha Hb _ h0 W0 _ HS0); [change (N.of_nat 6) with 6; clear - HL16; lia|].
    fold n. unfold W0 at 1. rewrite nfrz_f2.
    pose proof (Tv_f2 v' (plo x) (plo_le1 x Hx) Hv') as T1. fold W0 in T1.
    pose proof (Tv_rp v' (plo x) Hv' (plo_le1 x Hx)) as T2. pose proof (tdg_pl x Hx) as T3.
    cbn [Tv] in ETs. rewrite Lv' in T2, ETs. fold n in T2, ETs.
    pose proof (LpN_q P) as HLq. fold n in HLq.
    unfold hvO. rewrite (pow4_S n).
    fold Ys in EYs.
    set (Q := p4 n) in *. clearbody Q Ys.
    change (N.of_nat 6) with 6.
    clear - T1 T2 T3 ETs HLq EYs Hx Hh0 HL16 Hsz. unfold h0 in *.
    destruct x; cbn in Hx; try discriminate; cbn [phi_ plo tdg N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Definition winC (n k0 j k : nat) (y : N) : bool :=
  let M := p4 (S j) in
  let ea := (M - (2 * y + 2) mod M) mod M in let eb := (4 * ea + 8) mod M in
  Nat.leb 1 k0 && Nat.leb k0 j && Nat.leb (2 * k0 + j + 2) n && (8 * N.of_nat n + 7 <=? p4 k0)
  && crB4 n j ea && crB n j eb
  && (if y mod 4 =? 3 then
        let yl := (y + 1) mod M in crB4 n j yl && head1B k (lowW yl j) (8 * N.of_nat n)
      else
        let yl := (y + 3) mod M in
        (y mod 256 =? 189) && Nat.leb 3 j && crB4 n j yl && w3B (4 * N.of_nat n) (lowW (y - 1) j)).
Lemma mod_mod_mul Y a b : a <> 0 -> (Y mod (a * b)) mod a = Y mod a.
Proof. intro Ha. rewrite N.Div0.mod_mul_r, N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod. Qed.
Theorem cert_numC P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> winC (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY EYv Hsz HW. unfold winC in HW. cbv zeta in HW.
  apply andb_prop in HW as [HW Hcase]. apply andb_prop in HW as [HW Hb]. apply andb_prop in HW as [HW Ha].
  apply andb_prop in HW as [HW Hs0]. apply andb_prop in HW as [HW Hn]. apply andb_prop in HW as [Hk0 Hkj].
  apply Nat.leb_le in Hk0, Hkj, Hn. apply N.leb_le in Hs0.
  pose proof (mod4_low Y j) as E4.
  destruct (N.eqb_spec ((Y mod p4 (S j)) mod 4) 3) as [E3|E3].
  - apply andb_prop in Hcase as [Hy HB]. rewrite E4 in E3.
    exact (cert_num1 P rho gbc c Yd Y k0 j k HP Hr Hg Ed EY EYv Hsz E3 Hk0 Hkj Hn Hs0 Ha Hb Hy HB).
  - apply andb_prop in Hcase as [Hcase HB]. apply andb_prop in Hcase as [Hcase Hy].
    apply andb_prop in Hcase as [H189 Hj3]. apply N.eqb_eq in H189. apply Nat.leb_le in Hj3.
    assert (E256 : Y mod 256 = 189).
    { rewrite <- H189. symmetry.
      replace (p4 (S j)) with (256 * p4 (j - 3)).
      - apply mod_mod_mul. discriminate.
      - change 256 with (p4 4). rewrite <- p4_add. f_equal. f_equal. clear - Hj3. lia. }
    exact (cert_num3 P rho gbc c Yd Y k0 j HP Hr Hg Ed EY EYv Hsz E256 Hj3 Hk0 Hkj Hn Hs0 Ha Hb Hy HB).
Qed.
Definition certC (P : nat) (rho gbc : N) (k0 j k : nat) : bool :=
  let n := S P in
  let Yz := (psi (FE n tE) rho - Z.of_N gbc + (4 * Z.of_nat n + 8))%Z in
  let Y := Z.to_N Yz in
  (Z.leb 0 Yz && Nat.leb 2 P && (rho <=? LpN n - 1) && (4 <=? gbc) && (2 * Y <=? 5 * p4 n) &&
   winC n k0 j k (Y mod p4 (S j)))%bool.
Theorem certC_ok P rho gbc k0 j k c Yd : certC P rho gbc k0 j k = true ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  unfold certC. cbv zeta. intros H Ed EY.
  apply andb_prop in H as [H HWn]. apply andb_prop in H as [H Hsz]. apply andb_prop in H as [H Hg].
  apply andb_prop in H as [H Hr]. apply andb_prop in H as [H HP].
  apply N.leb_le in Hsz, Hg, Hr. apply Nat.leb_le in HP.
  apply (cert_numC P rho gbc c Yd (Z.to_N (psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))) k0 j k HP Hr Hg Ed EY);
    [|exact Hsz|exact HWn].
  apply Z.leb_le in H. rewrite Z2N.id by exact H. ring.
Qed.
Theorem certC_dec P rho gbc k0 j k : debB P = true -> certC P rho gbc k0 j k = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, debc P) /\ sf <= 2 * LpN (2 * P + 3).
Proof. intros Hd H. destruct (debB_spec P Hd) as (Yd & Ed & EY). exact (certC_ok P rho gbc k0 j k _ Yd H Ed EY). Qed.
