From L3 Require lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e19_land lin3e19_head lin3e19_step lin3e19_can lin3e19_cert lin3e28_head lin3e28_crit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_cert lin3e272_suffix lin3e272_child lin3e272_gate lin3e772_child.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem tail_margin P k0 j Y : let n := S P in let M := p4 (S j) in let y := Y mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  Y mod 2 = 1 -> 15 * Y + 15 <= 44 * p4 n ->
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
  assert (Hlo : 8*p4 (n - 1) <= 15*ea) by (clear - Eea Hsize Epn Hq1; gen4; lia).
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
  apply (tail_slope P k0 j ea Hk0 Hkj Hn Hsz He4 Hlo Hhi Hwa Hca Hwb Hcb s0 h0 W0 G HS HG).
  clearbody ea. change (hvO (S P) h0) with (hvO n h0). clear - EV Eea. gen4. lia.
Qed.
Theorem frozen_margin P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y + 15 <= 44 * p4 (S P) -> Y mod 4 = 3 ->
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
    apply (tail_margin P k0 (S m) Y Hk0 Hkj Hn Hs0 Hodd Hsz Ha Hb _ h0 W0 _ HS0); [clear - Hc8; lia|].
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
Theorem frozen_child_margin P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y + 15 <= 44 * p4 (S P) -> frozenGate (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 intros P0 R G S0 E V U H. unfold frozenGate in H. cbv zeta in H.
 apply andb_prop in H as [H B]. apply andb_prop in H as [H W].
 apply andb_prop in H as [H A]. apply andb_prop in H as [H D].
 apply andb_prop in H as [H C]. apply andb_prop in H as [H T].
 apply andb_prop in H as [H L]. apply andb_prop in H as [K J].
 apply N.eqb_eq in A. rewrite mod4_low in A.
 apply N.leb_le in T,L. apply Nat.leb_le in K,J.
 exact (frozen_margin P rho gbc c Yd Y k0 j k P0 R G S0 E V U A K J
   ltac:(clear - L;lia) T C D W B).
Qed.
