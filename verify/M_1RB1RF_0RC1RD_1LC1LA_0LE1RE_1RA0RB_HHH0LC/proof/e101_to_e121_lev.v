(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb d0_to_e12_ret d26_to_e65_const e106_to_e194_cut
 e109_to_e112_eb e12_to_e17_bval e19_to_e21_chk e22_to_e122_dig e22_to_e55_even e25_to_e74_c0 e26_to_e485_digits e29_to_e67_alg e36_to_e78_old
 e48_to_e88_norm e50_to_e87_run e52_to_e53_q3 e55_to_e63_step e56_to_e57_ev e67_to_e72_word e68_to_e71_cert e72_to_e74_stk e72_to_e76_stop
 e74_to_e196_spill e74_to_e84_seq e77_to_perf_ta e94_to_e109_gh e98_to_e130_ind m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e101_root.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d16_seeds lin3d18_frame lin3d24_leftend lin3d38_level0
 lin3e16_child lin3e23_body lin3e25_body lin3e67_pre lin3e69_seq lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk lin3e70_step lin3e72_run
 lin3e72_ind lin3e72_join lin3e84_even lin3e84_seq lin3e196_child lin3e91_sweep.
Lemma fzB_mk6 q R : lin3e51_wakef.fzB q R = mk6 *> [S0]^^0 *> ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. reflexivity. Qed.
Lemma Fin_fzrest q R : Fin R -> Fin ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. intro H. rewrite lin3b1_jump.rs_flat. apply (Fin_app [S1]). apply Fin_app. exact H. Qed.
Theorem child_short n (a : N) (G : nat) X : Nat.even n = false ->
  FF (2 * lp (seqL n) + 4) <= Z.of_N a + 2 -> Fin X ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N a + 2 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros En Ha HX. pose proof (memo_seq_closed n) as HR. pose proof HR as (HS & HN & HL & HNA).
  pose proof (lev_p (S n) (seqL n) ltac:(lia) HN HL) as Ep.
  assert (EQ : pk (S (S (S n))) = S (lp (seqL (S n)))) by (rewrite lp_S; cbn [pk Lp] in *; lia).
  destruct (even_S n En) as [He H2n].
  pose proof (pre_short (S n) (seqL n) H2n He HR (Z.of_N (a + 2)) ltac:(lia)) as PI.
  pose proof (tA_lbE (S n) (seqL n) H2n He HN HL) as HtA.
  assert (HF0 : 0 <= FF (2 * lp (seqL n) + 4) * FF (2 * lp (seqL n) + 4)) by nia.
  rewrite N2Z.id in PI.
  destruct (PI G X HX) as (sf & nf & gf & HsL & Eg & EN & Rn). rewrite EQ in HsL, Eg, Rn.
  exists sf, nf, gf. split; [exact HsL|]. unfold tAS. rewrite En. split; [lia|]. split; [lia|].
  change (retS ([2%nat; N.to_nat (a + 2)] ++ ?K) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K) v) in Rn.
  rewrite retS_two in Rn. replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in Rn by lia.
  assert (EK1 : map N.to_nat (pinchK n) =
                K1Z (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n)) ++ map N.to_nat (lTkA (seqL n))).
  { destruct (evC_facts _ _ _ _ _ _ _ (evC_real (S n) (seqL n) H2n He HR)) as (_ & _ & _ & _ & _ & Haff & HmR0 & _).
    unfold pinchK. cbn [seqL]. rewrite En. cbn [lTkA nextE]. unfold nTkAe. cbn [app skipn]. unfold K1Z. rewrite !map_cons, map_app.
    destruct HN as (Hp & HgA & HgB & HCs). rewrite (deb_dstk _ _ _ _ Hp HgA HgB HCs _ Haff).
    replace (N.to_nat (reTokE (seqL n))) with (3 + Z.to_nat (mRE (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n))))%nat
      by (unfold reTokE; lia).
    reflexivity. }
  rewrite EK1. exact Rn.
Qed.
Theorem root_law n (Zc : N) R : Nat.even n = false ->
  16 * FF (2 * lp (seqL n) + 4) <= Z.of_N Zc + 1 -> Fin R ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N Zc + 1 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    lin3w_wipe.CHr 0inf (map N.to_nat (pinchK n) ++ KA) (repeat Tp (N.to_nat Zc)) (lin3e51_wakef.fzB (S (lp (seqL (S n)))) R) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> lin3e51_wakef.fzB (S (lp (seqL (S n)))) R).
Proof.
  intros En HZ HR. set (q := S (lp (seqL (S n)))).
  assert (HF1 : 1 <= FF (2 * lp (seqL n) + 4)) by (unfold FF; apply (Z.pow_le_mono_r 4 0); lia).
  destruct (child_short n (Zc - 1) 0 ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R) En ltac:(lia) (Fin_fzrest q R HR))
    as (sf & nf & gf & Hs & Eg & En' & Rn).
  exists sf, nf, gf. split; [exact Hs|]. split; [subst q; lia|]. split; [exact En'|].
  pose proof (pinchK_ge2 n) as HK.
  pose proof (lin3e52_even.walk_outX (map N.to_nat (pinchK n)) [] (repeat Tp (N.to_nat Zc)) (lin3e51_wakef.fzB q R)) as W.
  rewrite app_nil_r in W. cbn [app] in W.
  assert (ES : N.to_nat Zc = S (N.to_nat (Zc - 1))) by lia.
  specialize (W HK ltac:(rewrite ES; reflexivity)).
  rewrite ES in W at 2. rewrite rs_tl0_rep in W.
  unfold lin3w_wipe.CHr in *. rewrite lin3s3_vdesc.ls_app4 in Rn |- *.
  eapply progress_trans; [exact W|]. rewrite fzB_mk6. fold q in Rn. exact Rn.
Qed.
End lin3e101_root.

Module lin3e101_link.
Import lin3b1_jump lin3c1_entry lin3d18_frame lin3d24_leftend lin3e16_child lin3e67_step lin3e72_ind lin3e50_sweep lin3r_rules lin3r_round lin3t_round
 lin3e25_body lin3e51_wakef lin3e56_memo lin3e84_seq lin3e96_ind lin3e101_root lin3e101_hand lin3k_phi lin3s7_blk.
Definition qL (m : nat) : nat := S (lp (seqL (S m))).
Definition LamOf (m : nat) (Zc : N) : Z := tAS m - eAz (S (S m)) - Z.of_N Zc - 1.
Theorem frozen_to_sweep m Zc g2 rr : Nat.even m = false -> Fin rr ->
  16 * FF (2 * lp (seqL m) + 4) <= Z.of_N Zc + 1 ->
  (LamOf m Zc) mod 4 = 0 -> 4 <= LamOf m Zc -> LandOK (qL m) (LamOf m Zc) -> (lin3e58_hand.hcost (qL m) <= g2)%nat ->
  exists s' np, (1 <= s' <= 2 * Lp (qL m))%nat /\
    UO (qL m) t1 s' = LamOf m Zc /\ UO (qL m) t1 (s' - 1) = LamOf m Zc - 4 /\
    NF (blkS (qL m) s') /\ Z.of_nat np = tAS m - 3 * Z.of_nat s' /\
    lin3w_wipe.CHr 0inf (map N.to_nat (pinchK m) ++ lin3d24_leftend.KA) (repeat Tp (N.to_nat Zc))
      (fzB (qL m) ([S1] *> [S0]^^g2 *> rr)) -[tm]->+
    lin3e50_sweep.rden (FO (qL m - 1) t1, 2 * LpN (qL m - 1) - 3, 2)%N (ls (Lpin m) (Kpar (qL m) s' ++ [O; np]))
      ([S0]^^(g2 - lin3e58_hand.hcost (qL m)) *> rr).
Proof.
  intros Hev HF HZ HM H4 HLd Hroom.
  set (q0 := qL m) in *. set (Lam := LamOf m Zc) in *.
  assert (HFR : Fin ([S1] *> [S0]^^g2 *> rr)) by (apply (Fin_app [S1]), Fin_pow, HF).
  destruct (root_law m Zc ([S1] *> [S0]^^g2 *> rr) Hev HZ HFR) as (sf & nf & gf & Hs & Eg & En & R2).
  change (S (lp (seqL (S m)))) with q0 in Hs, Eg, R2.
  assert (EL : UO q0 t1 sf - Z.of_nat gf = Lam) by (unfold Lam, LamOf; lia).
  assert (Hq1 : (2 <= q0)%nat) by (unfold q0, qL; rewrite lp_S; lia).
  assert (Eg2 : g2 = (lin3e58_hand.hcost q0 + (g2 - lin3e58_hand.hcost q0))%nat) by lia.
  rewrite Eg2 in R2 at 1 2.
  destruct (hand_law q0 q0 sf nf gf (g2 - lin3e58_hand.hcost q0) (Lpin m) rr ltac:(lia) Hq1 Hs ltac:(rewrite EL; exact HM) ltac:(rewrite EL; exact H4)
              ltac:(rewrite EL; exact HLd)) as (s' & Hs' & E1 & E2 & HN & R3).
  rewrite EL in E1, E2.
  exists s', (npar sf nf s'). split; [clear - Hs Hs'; subst q0; lia|]. split; [exact E1|]. split; [exact E2|]. split; [exact HN|].
  split; [unfold npar; lia|].
  rewrite Eg2 at 1. eapply progress_trans; [exact R2|].
  unfold lin3e50_sweep.rden.
  pose proof (lin3c1_entry.Lp_ge5 (q0 - 1) ltac:(lia)) as H5.
  rewrite LpN_eq.
  replace (2 * N.of_nat (Lp (q0 - 1)) - 3)%N with (N.of_nat (2 * Lp (q0 - 1) - 3)) by lia.
  rewrite phiFN_eq. cbn [phiF fst snd].
  exact R3.
Qed.
End lin3e101_link.

Module lin3e106_link.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3e16_child lin3s7_blk lin3e25_body lin3e65_const lin3e35_kap
 lin3e55_off lin3e56_memo lin3e63_step lin3e72_ind lin3e55_chk lin3e69_stop lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res
 lin3e50_sweep lin3e95_wake lin3e51_vseg lin3e51_wakef lin3c3_marker lin3e106_cons lin3e106_ev lin3e84_seq lin3e77_real lin3e91_sweep lin3e72_join
 lin3e76_stop lin3e76_num lin3e70_step lin3e96_ind lin3e101_hand lin3e101_link.
Lemma tAS_oddm m : Nat.even m = false -> tAS m = tAzE (seqL m).
Proof. intro E. unfold tAS. rewrite E. reflexivity. Qed.
Lemma qL_val m : qL m = (4 * lp (seqL m) + 11)%nat.
Proof. unfold qL. rewrite lp_S. lia. Qed.
Lemma FbStop_real m Fb1 : Nat.even m = false -> FbReal (S m) (seqL m) (FbStop m Fb1).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e69_stop.kOf_ge2 (S m) (seqL m) ltac:(lia) HN HL) as K2.
  pose proof (FbK_real (S m) (seqL m) Hm He HR 0 ltac:(lia) Fb1) as X. rewrite Nat.sub_0_r in X. exact X.
Qed.
Lemma LamOf_E m g I Zc : Nat.even m = false -> Z.of_N Zc = ZcE (S m) (seqL m) g I -> LamOf m Zc = LamE (S m) (seqL m) g I.
Proof. intros Em EZ. unfold LamOf, LamE. rewrite (tAS_oddm m Em), EZ. reflexivity. Qed.
Theorem even_end_to_sweep m Fb1 Ktop W0 r0 g h rr : Nat.even m = false -> Fin rr ->
  let l := seqL m in let p := lp l in let P0 := P0K (S m + 2) in let nn := (kOf l - i0K (S m + 2))%nat in
  let Fb := FbStop m Fb1 in
  let rhoa := rk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in let na := nk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in
  let Wa := Wk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in
  let G1 := G1F p (ost2 (oE l Fb)) in let F2 := Fb2F p (ost3 (oE l Fb)) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YF (S (S p)) p G1 F2) (GK (S m + 2) (kOf l))) + 16 in
  let q := (4 * p + 11)%nat in let b := N.to_nat (bneed P0) in
  Forall (le 2%nat) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> mk6 *> [S0]^^h *> rr ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let need := 4 * I + 12 * Z.of_nat p + 68 in
  need + Z.of_nat (lin3e58_hand.hcost q) <= Z.of_nat h ->
  16 * FF (2 * p + 4) <= Z.of_nat g + 1 ->
  ClE (S m) l + Z.of_nat g + Z.of_nat h + 4 <= tAzE l + 178 * aL (S (S m)) + 12 * Z.of_nat p + 120 ->
  let Lam := LamE (S m) l g I in
  LandOK q Lam ->
  Lam mod 4 = 0 /\ 4 <= Lam /\
  exists s' np, (1 <= s' <= 2 * Lp q)%nat /\ UO q t1 s' = Lam /\ UO q t1 (s' - 1) = Lam - 4 /\ NF (blkS q s') /\
    Z.of_nat np = tAzE l - 3 * Z.of_nat s' /\
    lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
    lin3e50_sweep.rden (FO (q - 1) t1, 2 * LpN (q - 1) - 3, 2)%N (ls (Lpin m) (Kpar q s' ++ [O; np]))
      ([S0]^^(Z.to_nat (Z.of_nat h - need) - lin3e58_hand.hcost q) *> rr).
Proof.
  intros Em HFin l p P0 nn Fb rhoa na Wa G1 F2 V q b HK HW Hrs Hg Hg4 I H1 H2 Hh need Hroom HFF HL4 Lam HLand.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR. fold l in HR.
  pose proof (FbStop_real m Fb1 Em) as HF. fold l Fb in HF.
  assert (HI0 : 0 <= I) by lia.
  assert (Hb : need <= Z.of_nat h) by lia.
  pose proof (zc_even (S m) l Fb Ktop W0 r0 g h rr Hm He HR HF) as ZC. cbv zeta in ZC.
  rewrite (need_even (S m) l Hm He HR Fb HF) in ZC.
  rewrite (zcgen_even (S m) l Hm He HR Fb HF g) in ZC.
  destruct (ZC HK HW Hrs Hg Hg4 H1 H2 Hh Hb) as [Z0' R1'].
  assert (EZc : KspE (S m) l + 3 * Z.of_N (GK (S m + 2) (kOf l)) + 16 * Z.of_nat (lp l) + 44 + Z.of_nat g + need = ZcE (S m) l g I)
    by (unfold ZcE, ClE, need, p; (clear - I l;lia)).
  assert (Z0 : 0 <= ZcE (S m) l g I) by (rewrite <- EZc; exact Z0').
  assert (R1 : lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
     lin3w_wipe.CHr (LbotE l Fb) [] (repeat Tp (Z.to_nat (ZcE (S m) l g I))) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_nat h - need)) *> rr)))
    by (rewrite <- EZc; exact R1').
  clear ZC Z0' R1'.
  assert (HgB : (N.to_nat (bneed (P0K (S m + 2))) <= g)%nat) by (fold P0 b; lia).
  pose proof (g_mod4 (S m) l Hm He HR Fb HF g HgB Hg4) as Hg1.
  pose proof (lamE_mod4 (S m) l Hm He HR Fb HF g I Hg1) as HM. fold Lam in HM.
  pose proof (lamE_ge4 (S m) l Hm He HR Fb HF g I h ltac:(fold p need; (clear - Hb need;lia)) ltac:(fold p; (clear - HL4 l p;lia))) as HG4. fold Lam in HG4.
  split; [exact HM|]. split; [exact HG4|].
  assert (EZN : Z.of_N (Z.to_N (ZcE (S m) l g I)) = ZcE (S m) l g I) by (clear - Hg I Z0 b l p q;lia).
  pose proof (LamOf_E m g I _ Em EZN) as ELam. fold l Lam in ELam.
  pose proof (qL_val m) as Eq. fold l p q in Eq.
  destruct (frozen_to_sweep m (Z.to_N (ZcE (S m) l g I)) (Z.to_nat (Z.of_nat h - need)) rr Em HFin) as (s' & np & Hs & E1 & E2 & HNF & Enp & R2).
  - fold l p. rewrite EZN. apply (zcE_F (S m) l Hm He HR Fb HF g I HI0 HFF).
  - rewrite ELam. exact HM.
  - rewrite ELam. exact HG4.
  - rewrite ELam, Eq. exact HLand.
  - rewrite Eq. clear - Hg Hroom b need p q;lia.
  - rewrite ELam, Eq in *. exists s', np. split; [exact Hs|]. split; [exact E1|]. split; [exact E2|]. split; [exact HNF|].
    split; [rewrite Enp, (tAS_oddm m Em); reflexivity|].
    eapply progress_trans; [exact R1|]. pose proof (leftE m Fb Em) as EL. fold l in EL. rewrite EL. rewrite Z_N_nat in R2. exact R2.
Qed.
End lin3e106_link.

Module lin3e112_cls.
Import Znumtheory Zpow_facts lin3e17_law lin3e98_inst lin3e109_num lin3e106_link lin3t_round lin3k_phi lin3d14_kappa lin3d16_epk lin3d18_frame
 lin3e16_child lin3e22_chk lin3e65_const lin3e69_lci lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e74_c0 lin3e74_run lin3e36_res lin3e23_end
 lin3e9_unit lin3e51_wakef lin3e106_ev lin3e84_seq lin3e91_sweep lin3e72_join lin3e70_step lin3e96_ind lin3e101_hand lin3e109_cst lin3e15_psi
 lin3s7_blk lin3e112_gap lin3e112_eb.
Local Open Scope Z_scope.
Notation qE m := (4 * lp (seqL m) + 11)%nat.
Notation nnE m := (lin3e63_step.kOf (seqL m) - i0K (S m + 2))%nat.
Notation gE m := (gOf (S m + 2) (nnE m)).
Notation hE m := (hOf (S m + 2) (nnE m)).
Notation IE m Fb1 := (VE (S m) (seqL m) (FbStop m Fb1) - (gE m - Z.of_N (bneed (P0K (S m + 2)))))%Z.
Notation LamL m Fb1 := (LamE (S m) (seqL m) (Z.to_nat (gE m)) (IE m Fb1)).
Notation aEB m Fb1 :=
  (tAzE (seqL m) + 3 * LamL m Fb1 - 3 * Z.of_nat (lin3d14_kappa.SW (qE m)) - 6 * Z.of_nat (qE m) - 2)%Z.
Notation kEB m Fb1 :=
  (- 4 * LamL m Fb1 + 4 * Z.of_nat (lin3d14_kappa.SW (qE m)) + 12 * Z.of_nat (qE m) + 29)%Z.
Theorem eb_seq m Fb1 : Nat.even m = false ->
  let p := lp (seqL m) in let q := qE m in let D := 4 * 4 ^ Z.of_nat q in
  let need := 4 * IE m Fb1 + 12 * Z.of_nat p + 68 in
  need + Z.of_nat (lin3e58_hand.hcost q) <= hE m /\
  16 * FF (2 * p + 4) <= gE m + 1 /\
  ClE (S m) (seqL m) + gE m + hE m + 4 <= tAzE (seqL m) + 178 * aL (S (S m)) + 12 * Z.of_nat p + 120 /\
  7 * D <= 10 * LamL m Fb1 /\ LamL m Fb1 <= 5 * D /\ 0 <= gE m /\ 0 <= IE m Fb1 /\ FF (2 * p + 4) * FF (2 * p + 4) = D.
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  exact (eb_arith (S m) (seqL m) (FbStop m Fb1) Hm He (memo_seq_closed m) (FbStop_real m Fb1 Em)).
Qed.
Theorem eb_gap m Fb1 s' np sp : Nat.even m = false ->
  (1 <= s' <= 2 * Lp (qE m))%nat -> UO (qE m) t1 s' = LamL m Fb1 -> NF (blkS (qE m) s') ->
  Z.of_nat np = tAzE (seqL m) - 3 * Z.of_nat s' ->
  N.of_nat sp = stOf (S (qE m)) (hbS (qE m) s') (idx (blkS (qE m) s' ++ [pD])) ->
  Z.of_N (aE sp np) = aEB m Fb1.
Proof.
  intros Em Hs EU HN Enp Esp.
  pose proof (par_gap (qE m) s' sp ltac:(lia) Hs HN Esp) as G. rewrite EU in G.
  unfold aE. rewrite nat_N_Z. lia.
Qed.
Theorem eb_cells m Fb1 s' sp : Nat.even m = false ->
  (1 <= s' <= 2 * Lp (qE m))%nat -> UO (qE m) t1 s' = LamL m Fb1 -> NF (blkS (qE m) s') ->
  N.of_nat sp = stOf (S (qE m)) (hbS (qE m) s') (idx (blkS (qE m) s' ++ [pD])) ->
  phiO (S (qE m)) sp = (2 :: (hdd (hbS (qE m) s') :: dg (blkS (qE m) s') ++ [0; 1]) ++ [0])%nat ->
  Z.of_nat (lin3e51_blife.clO (S (qE m)) sp) - 3 * Z.of_nat sp = kEB m Fb1.
Proof.
  intros Em Hs EU HN Esp Ephi.
  pose proof (par_cells (qE m) s' sp ltac:(lia) Hs HN Esp Ephi) as G. rewrite EU in G. lia.
Qed.
Lemma SW_le P : (lin3d14_kappa.SW P <= 3 * P)%nat.
Proof. unfold lin3d14_kappa.SW. pose proof (lin3d14_kappa.dsum_dg_le (blk P (Lp P - 1))) as H. rewrite blk_len in H. exact H. Qed.
Lemma qE_pk m : Nat.even m = false -> qE m = (46 * Lp (S (S m)) + 13)%nat.
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  destruct (re_basic (S m) (seqL m) Hm He (memo_seq_closed m)) as (Pa & _). unfold aL in Pa. cbn [Lp] in *. lia.
Qed.
Lemma SW_qE m : Nat.even m = false -> lin3d14_kappa.SW (qE m) = (qE m - 1)%nat.
Proof. intro Em. rewrite (qE_pk m Em), (lin3d16_epk.SW_pk (S (S m)) ltac:(lia)). lia. Qed.
Theorem aEB_closed m Fb1 : Nat.even m = false ->
  aEB m Fb1 = tAzE (seqL m) + 3 * LamL m Fb1 - 9 * Z.of_nat (qE m) + 1 /\
  kEB m Fb1 = - 4 * LamL m Fb1 + 16 * Z.of_nat (qE m) + 25.
Proof. intro Em. rewrite (SW_qE m Em). split; lia. Qed.
Theorem eb_class m Fb1 : Nat.even m = false ->
  let p' := lp (seqL (S m)) in
  cFS m + 4 <= aEB m Fb1 /\ aEB m Fb1 < thrS m /\
  (aEB m Fb1 - cFS m - 4) + 4 ^ Z.of_nat (S (qE m)) + 16 ^ Z.of_nat p' <= EvEK p' (lin3e23_end.x0N (S (S m) + 2)).
Proof.
  intros Em p'.
  destruct (eb_seq m Fb1 Em) as (_ & _ & _ & L1 & L2 & _ & _ & _). cbv zeta in L1, L2.
  pose proof (memo_seq_closed (S m)) as HR'.
  destruct (lin3e74_c0.EV0_bd (S (S m)) (seqL (S m)) ltac:(lia) HR' (na_seq (S m))) as [EB _]. fold p' in EB.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  destruct (re_basic (S m) (seqL m) Hm He HR) as (Pa & A21 & _).
  assert (Ep' : p' = (qE m - 1)%nat) by (unfold p'; rewrite lp_S; lia).
  assert (Eq : Z.of_nat (qE m) = 184 * aL (S m) + 59) by lia.
  pose proof (lin3e17_law.LpN_Z p') as EL. fold (LN_ p') in EL.
  replace (S p') with (qE m) in EL by lia.
  pose proof (SW_le (qE m)) as HS.
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  pose proof (pow4_lin (qE m - 10)) as PL.
  assert (E4 : 4 ^ Z.of_nat (qE m) = 1048576 * 4 ^ Z.of_nat (qE m - 10)).
  { replace (Z.of_nat (qE m)) with (10 + Z.of_nat (qE m - 10)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (ES : 4 ^ Z.of_nat (S (qE m)) = 4 * 4 ^ Z.of_nat (qE m)) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  assert (EQ : 16 * 16 ^ Z.of_nat p' = 4 ^ Z.of_nat (qE m) * 4 ^ Z.of_nat (qE m)).
  { rewrite <- Z.pow_add_r by (clear - A21 Pa;lia). change 16 with (4 ^ 2) at 2. rewrite <- Z.pow_mul_r by (clear - p';lia).
    change 16 with (4 ^ 2). rewrite <- Z.pow_add_r by lia. f_equal. clear - A21 Ep' Pa p';lia. }
  unfold thrS, cFS. rewrite (tAS_oddm m Em). fold p'. rewrite EaS, ES.
  set (w := 4 ^ Z.of_nat (qE m)) in *. set (w0 := 4 ^ Z.of_nat (qE m - 10)) in *.
  assert (W2 : 1048576 * w <= w * w) by (apply Z.mul_le_mono_nonneg_r; (clear - A21 E4 EL PL Pa p' w w0;lia)).
  set (ww := w * w) in *. set (Qq := 16 ^ Z.of_nat p') in *.
  set (ev := EvEK p' (lin3e23_end.x0N (S (S m) + 2))) in *. set (Lam := LamL m Fb1) in *. set (tA := tAzE (seqL m)) in *.
  set (sw := lin3d14_kappa.SW (qE m)) in *. set (a := aL (S m)) in *. set (Ln := LN_ p') in *.
  clearbody ww Qq ev Lam tA sw a Ln w0. lia.
Qed.
End lin3e112_cls.

Module lin3e112_join.
Import Znumtheory Zpow_facts lin3e94_trunc lin3e98_inst lin3e106_link lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d18_frame lin3e16_child
 lin3e25_body lin3e65_const lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res
 lin3e21_res lin3e51_wakef lin3e9_inv lin3e17_any lin3e106_ev lin3e84_seq lin3e91_sweep lin3e72_join lin3e70_step lin3e96_ind lin3e101_hand
 lin3e106_ea lin3e109_alt lin3e109_gh lin3e109_cst lin3e93_sweep lin3e82_word lin3e15_psi lin3e50_sweep lin3b1_jump lin3s7_blk lin3e112_cls.
Local Open Scope Z_scope.
Lemma endE1 Z P l n r : okG Z -> length Z = P ->
  cfgK K1 [] Z l n r = rden (FE P t1, idx Z, N.of_nat n) l r.
Proof.
  intros HZ HL. destruct (okG_blk Z HZ) as (_ & Hlt & HB). rewrite HL in Hlt, HB.
  unfold cfgK, rden. cbn [isV rin tin kT phiFN]. unfold phiEN. rewrite Nat2N.id, blkFast_eq, HB. reflexivity.
Qed.
Lemma Fin_trailR Gs : forall v, Fin v -> Fin (trailR Gs v).
Proof. induction Gs as [|G Gs IH]; intros v Hv; [exact Hv|]. cbn [trailR]. apply Fin_app, Fin_pow, IH, Hv. Qed.
Theorem EB_join_raw m Fb1 n Gx objs R cf : Nat.even m = false ->
  let m0 := S m in let l := seqL m in let Fb := FbStop m Fb1 in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka)%nat in
  let na := nk P0 (dK ka) (G0K ka) nn in let Wa := Wk P0 (dK ka) (G0K ka) nn in
  let V := VE m0 l Fb in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  let need := 4 * I + 12 * Z.of_nat p + 68 in
  (1 <= n)%nat ->
  TrS ka nn n Gx objs R (resN (LE l Fb) [(na, Wa)]) cf ->
  need + Z.of_nat (lin3e58_hand.hcost q) <= h ->
  16 * FF (2 * p + 4) <= g + 1 ->
  ClE (S m) l + g + h + 4 <= tAzE l + 178 * aL (S (S m)) + 12 * Z.of_nat p + 120 ->
  LandOK q (LamE (S m) l (Z.to_nat g) I) ->
  exists s' np, (1 <= s' <= 2 * Lp q)%nat /\ UO q t1 s' = LamE (S m) l (Z.to_nat g) I /\
    Z.of_nat np = tAzE l - 3 * Z.of_nat s' /\ Forall (le 2%nat) (Kpar q s') /\ NF (blkS q s') /\
    progress tm cf (rden (FO (q - 1) t1, 2 * LpN (q - 1) - 3, 2)%N (ls (Lpin m) (Kpar q s' ++ [O; np]))
      ([S0]^^(Z.to_nat (h - need) - lin3e58_hand.hcost q) *> rrOf ka nn n Gx objs R)).
Proof.
  intros Em m0 l Fb ka p P0 nn na Wa V q b g h I need Hn1 HI Q1 Q2 Q3 Q4.
  destruct (even_S m Em) as [He Hm]. fold m0 in He, Hm.
  pose proof (memo_seq_closed m) as HR. fold l m0 in HR.
  pose proof (FbStop_real m Fb1 Em) as HF. fold l Fb m0 in HF.
  destruct (even_premises m0 l Fb Hm He HR HF) as (N4 & G1 & G2 & G3 & G4 & G5 & G6 & _).
  fold ka p P0 nn V q b g h I in N4, G1, G2, G3, G4, G5, G6.
  pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l Hm He HN HL) as (FT & _).
  assert (Hk : (3 <= ka)%nat) by (unfold ka; (clear - Hm m0;lia)).
  assert (Hb0 : 0 <= b) by (unfold b; lia).
  destruct (trs_shape ka nn Hk FT n Gx objs R _ cf N4 Hn1 ltac:(fold g; (clear - G1 G2 N4 P0 b g ka l nn p q;lia)) ltac:(fold h; (clear - G5 N4 h ka l nn p q;lia)) HI) as (Ktop & r0 & -> & HK & HZ).
  set (rr := rrOf ka nn n Gx objs R) in *. fold g h P0 in HZ.
  assert (HFin : Fin rr).
  { unfold rr, rrOf. apply Fin_trailR. apply (Fin_app ([S1]^^6)), Fin_pow, Fin_den. }
  pose proof (even_end_to_sweep m Fb1 Ktop [Tp] r0 (Z.to_nat g) (Z.to_nat h) rr Em HFin) as EC. cbv zeta in EC.
  fold l m0 Fb in EC. fold ka P0 nn na Wa p q in EC. fold (VE m0 l Fb) in EC. fold V in EC.
  assert (Eb : Z.of_nat (N.to_nat (bneed P0)) = b) by (unfold b; (clear - P0; lia)).
  assert (Egb : Z.of_nat (Z.to_nat g - N.to_nat (bneed P0)) = g - b) by (clear - Eb G1 G2 G5 N4 P0 b g h ka l nn p q; lia).
  rewrite Egb in EC. rewrite !Z2Nat.id in EC by (first [clear - Egb G1 G2 G5 N4 P0 b g h ka l nn p q; lia | clear - G5 N4 h ka l nn p q; lia | lia]). fold I need in EC.
  specialize (EC HK eq_refl HZ ltac:((clear - Eb Egb G1 G2 G5 N4 P0 b g h ka l nn p q; lia))).
  assert (M4 : ((Z.to_nat g - N.to_nat (bneed P0)) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  specialize (EC M4 G3 G4 ltac:((clear - G3 G5 I N4 Q1 h ka l need nn p q; lia)) Q1 Q2 Q3 Q4).
  destruct EC as (_ & _ & s' & np & B1 & B2 & B3 & B4 & B5 & B6).
  exists s', np. split; [exact B1|]. split; [exact B2|]. split; [exact B5|].
  destruct (parent_law q s' ltac:(unfold q; (clear - Egb G1 G2 N4 P0 b g ka l nn p q; lia)) ltac:(clear - B1 q;lia) B4) as (HKp & _).
  split; [exact HKp|]. split; [exact B4|exact B6].
Qed.
Lemma endO0 W P l n r : length W = P -> (5 <= LpN P)%N -> W = blkN P (LpN P - 4) ->
  cfgK K1 [0%nat] W l n r = rden (FO P t1, 2 * LpN P - 3, N.of_nat n)%N l r.
Proof.
  intros HL H5 ->. unfold cfgK, rden. cbn [isV rin tin kT phiFN]. unfold phiON.
  replace (2 * LpN P - 3 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
  replace (2 * LpN P - 3 <=? LpN P)%N with false by (symmetry; apply N.leb_gt; lia).
  rewrite Nat2N.id, blkFast_eq. replace (2 * LpN P - 3 - LpN P - 1)%N with (LpN P - 4)%N by lia. reflexivity.
Qed.
Notation GE m Fb1 :=
  (Z.to_nat (hE m - (4 * IE m Fb1 + 12 * Z.of_nat (lp (seqL m)) + 68)) - lin3e58_hand.hcost (qE m))%nat.
Notation WcE m := (blkN (qE m - 1) (LpN (qE m - 1) - 4)).
Notation scE m Fb1 := ((K1, [0%nat], (qE m - 1)%nat, Ew (WcE m) - Z.of_nat (GE m Fb1)) : sst).
Notation aEBN m Fb1 := (Z.to_N (aEB m Fb1)).
Theorem EB_join m Fb1 n Gx objs R cf : Nat.even m = false ->
  let l := seqL m in let q := qE m in let ka := (S m + 2)%nat in let P0 := P0K ka in
  let na := nk P0 (dK ka) (G0K ka) (nnE m) in let Wa := Wk P0 (dK ka) (G0K ka) (nnE m) in
  (1 <= n)%nat ->
  TrS ka (nnE m) n Gx objs R (resN (LE l (FbStop m Fb1)) [(na, Wa)]) cf ->
  LandOK q (LamL m Fb1) ->
  exists s' np, (1 <= s' <= 2 * Lp q)%nat /\ UO q t1 s' = LamL m Fb1 /\ NF (blkS q s') /\
    Z.of_nat np = tAzE l - 3 * Z.of_nat s' /\
    progress tm cf (rden (FO (q - 1) t1, 2 * LpN (q - 1) - 3, 2)%N (ls (Lpin m) (Kpar q s' ++ [O; np]))
      ([S0]^^(GE m Fb1) *> rrOf ka (nnE m) n Gx objs R)).
Proof.
  intros Em l q ka P0 na Wa Hn1 HI Q4.
  destruct (eb_seq m Fb1 Em) as (Q1 & Q2 & Q3 & _).
  cbv zeta in Q1, Q2, Q3.
  destruct (EB_join_raw m Fb1 n Gx objs R cf Em Hn1 HI Q1 Q2 Q3 Q4) as (s' & np & B1 & B2 & B5 & _ & B4 & RR).
  exists s', np. split; [exact B1|]. split; [exact B2|]. split; [exact B4|]. split; [exact B5|exact RR].
Qed.
End lin3e112_join.

Module lin3e121_lev.
Import Znumtheory Zpow_facts lin3e17_law lin3e109_num lin3e106_link lin3k_phi lin3e16_child lin3e22_chk lin3e65_const lin3e69_lci lin3e35_kap
 lin3e56_memo lin3e72_ind lin3e23_end lin3e51_wakef lin3e84_seq lin3e72_join lin3e70_step lin3e96_ind lin3e109_alt lin3e112_eb lin3e112_cls
 lin3e112_join lin3e106_ev.
Local Open Scope Z_scope.
Theorem lam_mod4 m Fb1 : Nat.even m = false -> LamL m Fb1 mod 4 = 0.
Proof.
  intro Em. destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  pose proof (FbStop_real m Fb1 Em) as HF.
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He HR HF) as (_ & G1 & G2 & _). cbv zeta in G1, G2.
  assert (Egb : Z.of_nat (Z.to_nat (gE m) - N.to_nat (bneed (P0K (S m + 2)))) = gE m - Z.of_N (bneed (P0K (S m + 2)))) by lia.
  assert (HgB : (N.to_nat (bneed (P0K (S m + 2))) <= Z.to_nat (gE m))%nat) by lia.
  assert (Hg4 : ((Z.to_nat (gE m) - N.to_nat (bneed (P0K (S m + 2)))) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  pose proof (g_mod4 (S m) (seqL m) Hm He HR (FbStop m Fb1) HF _ HgB Hg4) as Hg1.
  exact (lamE_mod4 (S m) (seqL m) Hm He HR (FbStop m Fb1) HF _ (IE m Fb1) Hg1).
Qed.
Lemma tA_pos m (Fb1 : N) : Nat.even m = false -> 0 <= tAzE (seqL m).
Proof.
  intro Em. destruct (eb_seq m Fb1 Em) as (_ & Q2 & Q3 & _ & _ & Hg & _ & _). cbv zeta in Q2, Q3.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  pose proof (FbStop_real m Fb1 Em) as HF.
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He HR HF) as (_ & _ & _ & _ & _ & G5 & _). cbv zeta in G5.
  pose proof (ClE_pos (S m) (seqL m) Hm He HR (FbStop m Fb1) HF) as CP.
  destruct (re_basic (S m) (seqL m) Hm He HR) as (Pa & A21 & _).
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  pose proof (pow4_lin (2 * lp (seqL m) + 4 + 2)) as PL. unfold lin3e16_child.FF in Q2.
  rewrite EaS in Q3.
  set (w := 4 ^ Z.of_nat (2 * lp (seqL m) + 4 + 2)) in *. set (g := gE m) in *. set (h := hE m) in *.
  set (cl := ClE (S m) (seqL m)) in *. set (a := aL (S m)) in *. set (tA := tAzE (seqL m)) in *.
  clearbody w g h cl a tA. lia.
Qed.
Theorem eb_gapL m Fb1 : Nat.even m = false ->
  cFS m + 4100 <= aEB m Fb1 /\ (aEB m Fb1 - cFS m - 4) mod 4 = 1 /\ 0 <= aEB m Fb1.
Proof.
  intros Em. set (p' := lp (seqL (S m))). pose proof (tA_pos m Fb1 Em) as TP.
  destruct (eb_seq m Fb1 Em) as (_ & _ & _ & L1 & L2 & _ & _ & _). cbv zeta in L1, L2.
  pose proof (lam_mod4 m Fb1 Em) as LM.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  destruct (re_basic (S m) (seqL m) Hm He HR) as (Pa & A21 & _).
  assert (Ep' : p' = (qE m - 1)%nat) by (unfold p'; rewrite lp_S; lia).
  assert (Eq : Z.of_nat (qE m) = 184 * aL (S m) + 59) by lia.
  pose proof (lin3e17_law.LpN_Z p') as EL. fold (LN_ p') in EL.
  replace (S p') with (qE m) in EL by lia.
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  pose proof (pow4_lin (qE m - 10)) as PL.
  assert (E4 : 4 ^ Z.of_nat (qE m) = 1048576 * 4 ^ Z.of_nat (qE m - 10)).
  { replace (Z.of_nat (qE m)) with (10 + Z.of_nat (qE m - 10)) by lia. rewrite Z.pow_add_r by (clear - A21 Pa;lia). reflexivity. }
  destruct (aEB_closed m Fb1 Em) as [Ea _]. rewrite Ea.
  unfold cFS. rewrite (tAS_oddm m Em). fold p'. rewrite EaS.
  set (w := 4 ^ Z.of_nat (qE m)) in *. set (w0 := 4 ^ Z.of_nat (qE m - 10)) in *.
  set (Lam := LamL m Fb1) in *. set (tA := tAzE (seqL m)) in *.
  set (a := aL (S m)) in *. set (Ln := LN_ p') in *.
  clearbody Lam tA a Ln w0.
  split; [lia|]. split; [clear L1 L2 E4 PL EL; clearbody w; lia|]. clear - E4 EL Ea L1 LM PL Pa TP w;lia.
Qed.
Theorem eb_far m Fb1 : Nat.even m = false ->
  let p' := lp (seqL (S m)) in let Fb := Fb0of m (aEBN m Fb1) in
  (4100 <= Fb)%N /\ ((Fb - 4) mod 4 = 1)%N /\ cFS m <= Z.of_N (aEBN m Fb1) /\
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat (S (qE m)) + 16 ^ Z.of_nat p' <= EvEK p' (lin3e23_end.x0N (S (S m) + 2)).
Proof.
  intros Em p' Fb. destruct (eb_gapL m Fb1 Em) as (G1 & G2 & G3). destruct (eb_class m Fb1 Em) as (_ & _ & C3). cbv zeta in C3. fold p' in C3.
  set (aa := aEB m Fb1) in *. set (cf := cFS m) in *.
  assert (EFb : Z.of_N Fb = aa - cf).
  { unfold Fb. rewrite Fb0of_eq. fold cf. lia. }
  assert (EF : Z.of_N (Fb - 4) = aa - cf - 4) by lia.
  split; [lia|]. split; [|split; [lia|rewrite EF; exact C3]].
  apply N2Z.inj. rewrite N2Z.inj_mod, EF. change (Z.of_N 4) with 4. rewrite G2. reflexivity.
Qed.
End lin3e121_lev.
