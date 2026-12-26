From L3 Require lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3r20_jumpc lin3e0_fastphi lin3e19_land lin3e19_head lin3e19_step lin3e19_can lin3e19_cert lin3e28_head lin3e28_crit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_cert lin3e272_suffix lin3e272_child.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem cert_num_frozen P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> Y mod 4 = 3 ->
  let M := p4 (S j) in let y := Y mod M in let yl := (y + 1) mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= S P)%nat -> 8 * N.of_nat (S P) + 7 <= p4 k0 ->
  crB4 (S P) j ea' = true -> crB (S P) j eb' = true -> freezeB (S P) j yl = true ->
  head1B k (lowW yl j) (8 * N.of_nat (S P)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY EYv Hsz Hmod M y yl ea' eb' Hk0 Hkj Hn Hs0 Ha Hb Hy HB.
  set (n := S P) in *.
  assert (Hodd : Y mod 2 = 1) by (apply (odd_of_mod4 Y 3 Hmod); reflexivity).
  assert (Hpj : p4 k0 <= p4 j) by (apply N.pow_le_mono_r; [lia | clear - Hkj; lia]).
  assert (Hs4 : 4 * N.of_nat n + 7 <= p4 j) by (clear - Hs0 Hpj; gen4; lia).
  assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia). assert (Hjn : (S j <= n)%nat) by (clear - Hn Hk0; lia).
  set (Yl := Y + 1).
  assert (Eyl : Yl mod M = yl) by (unfold yl, y, Yl; rewrite N.Div0.add_mod_idemp_l; reflexivity).
  unfold M in Eyl. rewrite <- Eyl in Hy, HB. unfold freezeB in Hy.
  rewrite <- lin3r20_jumpc.lowW_mod in Hy,HB.
  assert (Yl4 : Yl mod 4 = 0).
  { unfold Yl. pose proof (N.div_mod Y 4 ltac:(lia)) as D. rewrite Hmod in D. rewrite D.
    replace (4 * (Y / 4) + 3 + 1) with ((Y / 4 + 1) * 4) by lia. apply N.Div0.mod_mul. }
  assert (HYlt : Yl < p4 (S n)).
  { unfold Yl. rewrite (pow4_S n). pose proof (p4_pos n) as Hp. clear - Hsz Hp. gen4. lia. }
  assert (ETv : Tv (lowW Yl n) = Yl).
  { pose proof (Tv_lowW Yl n) as E. rewrite Yl4, N.add_0_r, (N.mod_small _ _ HYlt) in E. exact E. }
  assert (Hjn' : (j <= n)%nat) by (clear - Hjn; lia).
  pose proof (frozen_low n j Yl Hjn' Hy) as HokJ.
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
  apply (cert_frozen1 P rho gbc c Yd (S k) (2 + c0) (x :: v) h0 W0 HP Hr); try assumption.
  - clear - Hg. lia.
  - rewrite ETv. unfold Yl. fold n. clear - EYv Hg. lia.
  - unfold h0. rewrite Nat2N.id. exact (head1 x v k W0 c0 HnJ HK).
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
