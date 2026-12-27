(* 25 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d26_to_e65_const d31_to_e16_pi e101_to_e121_lev e111_to_e612_bound e116_to_e208_marker e12_to_e17_bval e17_to_e19_step e17_to_f74_low e19_to_e21_chk
 e22_to_e122_dig e22_to_e55_even e25_to_e74_c0 e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e29_to_e67_alg e331_pack_to_pack e33_to_e115_p10
 e35_to_e702_cancel e36_to_e78_old e48_to_e88_norm e49_to_e95_spec e50_to_e87_run e51_to_e111_item e51_to_e93_frz e55_to_e63_step e56_to_e57_ev
 e67_to_e72_word e68_to_e71_cert e72_climb_to_climb e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e77_to_perf_ta e83_to_e89_tokj
 e89_to_e701_range e93_to_e612_life e94_to_e109_gh m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e116_reach.
Import lin3k_phi lin3b1_jump lin3e15_psi lin3e82_word lin3e9_unit lin3e17_word.
Definition hbOfh (h : nat) : bool := Nat.eqb h 0.
Lemma hdd_hbOfh h : h <= 1 -> hdd (hbOfh h) = h.
Proof. destruct h as [|[|h]]; cbn; intros; lia. Qed.
Lemma regP_phiO q h Z : okG Z -> length Z = q -> (1 <= idx Z)%N -> h <= 1 ->
  regP [h] Z = enc (phiO q (N.to_nat (stOf q (hbOfh h) (idx Z)))) /\ (stOf q (hbOfh h) (idx Z) <= 2 * LpN q)%N.
Proof.
  intros HZ HL H1 Hh. destruct (okG_blk Z HZ) as (_ & Hlt & _). rewrite HL in Hlt.
  destruct (reg_phi q (hbOfh h) Z HZ HL H1) as [E _]. destruct (phiFN_O q (stOf q (hbOfh h) (idx Z))) as [E2 _].
  rewrite E2 in E. split.
  - rewrite E. unfold reg, regP. rewrite (hdd_hbOfh h Hh). reflexivity.
  - exact (proj2 (proj2 (proj2 (stOf_spec q (hbOfh h) (idx Z) Hlt H1)))).
Qed.
End lin3e116_reach.

Module lin3e137_emp.
Import lin3e16_turn lin3e35_wok lin3e26_step Znumtheory Zpow_facts lin3e35_size lin3e33_trunc lin3e94_reg lin3e94_trunc lin3e94_end lin3r_rules
 lin3r_round lin3k_phi lin3b2_rle lin3d31_child lin3e35_kap lin3e35_cst lin3e55_off lin3e72_ind lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK
 lin3e29_chain lin3e21_res lin3e77_end lin3e9_inv lin3e77_real lin3e96_ind lin3e50_sweep.
Local Open Scope Z_scope.
Theorem trs_chr_any ka a n Gx objs R l cf : (3 <= ka)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  TrS ka a n Gx objs R l cf ->
  exists (X0 : N) Ktop r0, (2 <= X0)%N /\
    30 * (Z.of_N X0 - 6) = L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
                             (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (a - 2))) /\
    cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(N.to_nat (X0 - 2)) *>
      trailR (map (fun r => (fB (P0K ka) r - 2)%N) (rzT ka i n))
             ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den (runsT (PK ka) objs R) 0inf).
Proof.
  intros Hk i HI. unfold TrS, InvS in HI. fold i in HI.
  destruct HI as (X0 & HS & HX0 & Hne & (_ & HRg & _) & _ & EL30).
  assert (HXs : Forall (fun X => (2 <= X)%N) (map (fB (P0K ka)) (rzT ka i n))).
  { apply Forall_forall. intros X HX. apply in_map_iff in HX as (r & <- & Hr).
    rewrite Forall_forall in HRg.
    pose proof (fB_big (P0K ka) (hK ka) (clK ka) (hl_K ka Hk) (crK ka) (res_K ka Hk) ltac:(pose proof (P0_ge ka Hk); lia) r (HRg r Hr)) as [H _]. lia. }
  destruct (walk_chr _ _ _ _ _ _ _ HX0 HXs HS) as (Ktop & r0 & E & HK & HZ).
  exists X0, Ktop, r0. split; [exact HX0|]. split; [exact EL30|]. split; [exact E|]. split; [exact HK|].
  rewrite HZ, map_map. reflexivity.
Qed.
Theorem end2_gen PE wJ s K' cnt st c l Ktop W0 r0 Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  stk (dg wJ) = s :: K' -> specSt PE wJ cnt = Some (st, c) ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat c) *> Z ->
  lin3w_wipe.CHr (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) ++ [0; N.to_nat cnt])%nat) Ktop W0 r0 -[tm]->* rden st l Z.
Proof.
  intros HK HW Hs HS HZ.
  rewrite app_assoc, (spec_toks s K' (dg wJ) Hs).
  pose proof (toks_walk l (N.to_nat cnt) (1 :: dg wJ ++ [0; 0])%nat Ktop W0 r0 HK HW ltac:(discriminate)) as R4.
  cbn [inc_head] in R4. rewrite HZ in R4.
  eapply evstep_trans; [exact R4|]. exact (specSt_ok PE wJ cnt st c l Z HS).
Qed.
Theorem end2_odd m0 l Fb0 st cs Ktop W0 r0 Z :
  specO m0 l Fb0 = Some (st, cs) -> Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat cs) *> Z ->
  lin3w_wipe.CHr (LOd m0 l Fb0) Ktop W0 r0 -[tm]->* rden st (LbotO l) Z.
Proof.
  intros HS HK HW HZ. unfold specO in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  match type of HS with specSt ?PE ?wJ ?cnt = _ =>
    destruct (stk (dg wJ)) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|];
    pose proof (end2_gen PE wJ s K' cnt st cs (LbotO l) Ktop W0 r0 Z HK HW Es HS HZ) as X end.
  unfold LOd, LO, firstToks. rewrite Es. rewrite Z_N_nat in X. exact X.
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ.
Theorem end2_even l Fb st cs Ktop W0 r0 Z :
  specE l Fb = Some (st, cs) -> Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat cs) *> Z ->
  lin3w_wipe.CHr (LE l Fb) Ktop W0 r0 -[tm]->* rden st (LbotE l Fb) Z.
Proof.
  intros HS HK HW HZ. unfold specE in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  match type of HS with specSt ?PE ?wJ ?cnt = _ =>
    destruct (stk (dg wJ)) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|];
    pose proof (end2_gen PE wJ s K' cnt st cs (LbotE l Fb) Ktop W0 r0 Z HK HW Es HS HZ) as X end.
  unfold LE, toksF. rewrite Es. rewrite Z_N_nat in X. exact X.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ.
Definition LbotL (m : nat) (Fb1 : N) : side := if Nat.even m then LbotO (seqL m) else LbotE (seqL m) (FbStop m Fb1).
End lin3e137_emp.

Module lin3e137_end.
Import Znumtheory Zpow_facts lin3e109_num lin3e72_ind lin3e36_resK lin3e72_join lin3e96_ind.
Local Open Scope Z_scope.
Lemma fitsL m : fitsK (S m + 2) (nnL m) /\ (4 <= nnL m)%nat.
Proof.
  pose proof (memo_seq_closed m) as HR. unfold nnL. destruct (Nat.even m) eqn:E.
  - assert (Ho : Nat.odd (S m) = true) by (rewrite Nat.odd_succ; exact E).
    pose proof (lin3e109_num.ro_basic (S m) (seqL m) ltac:(lia) Ho HR) as B. cbv zeta in B.
    destruct B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & HF & _). split; [exact HF|exact H4].
  - assert (He : Nat.even (S m) = true) by (rewrite Nat.even_succ; unfold Nat.odd; rewrite E; reflexivity).
    assert (Hm : (2 <= S m)%nat) by (destruct m; [discriminate E|lia]).
    pose proof (lin3e109_num.re_basic (S m) (seqL m) Hm He HR) as B. cbv zeta in B.
    destruct B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & HF & _). split; [exact HF|exact H4].
Qed.
End lin3e137_end.

Module lin3e138_carry.
Import lin3e17_any.
Local Open Scope nat_scope.
Lemma Ew_lb w : (- (4 ^ Z.of_nat (S (length w)) - 4) <= 3 * Ew w)%Z.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. cbn [Ew length]. rewrite (p4S (S (length v))).
  pose proof (p4pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
End lin3e138_carry.

Module lin3e140_dth.
Import Znumtheory Zpow_facts lin3e106_link lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d25_train lin3d38_level0 lin3e23_body
 lin3e56_memo lin3e72_ind lin3e9_unit lin3e95_odd lin3e95_even lin3e95_end lin3c3_marker lin3e17_any lin3e84_seq lin3e91_sweep lin3e96_ind
 lin3e93_sweep lin3e82_word lin3e15_psi lin3e50_sweep lin3b1_jump lin3e107_cfold lin3e137_emp.
Local Open Scope Z_scope.
Lemma spec_cfgK q h Z n l r : okG Z -> length Z = q -> (1 <= idx Z)%N -> (h <= 1)%nat ->
  lin3e50_sweep.rden (FO q tE, lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z), n) l r
  = lin3e93_sweep.cfgK lin3e93_sweep.KE [h] Z l (N.to_nat n) r.
Proof.
  intros HZ HL H1 Hh. destruct (lin3e116_reach.regP_phiO q h Z HZ HL H1 Hh) as [E _].
  rewrite lin3e136_gap.cfgK_P by discriminate. cbn [lin3e93_sweep.kT]. rewrite E.
  unfold lin3e50_sweep.rden.
  destruct (lin3e9_unit.phiFN_O q (lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z))) as [E2 _].
  change (fst (phiFN (FO q tE) ?s)) with (fst (phiFN (FO q t1) s)).
  rewrite E2. reflexivity.
Qed.
Theorem death_pinch q h Z n G K r : (2 <= q)%nat -> okG Z -> length Z = q -> (1 <= idx Z)%N -> (h <= 1)%nat ->
  Forall (le 2%nat) K ->
  12 * Z.of_nat q <= Ew Z -> (12 * q <= N.to_nat G)%nat ->
  let Iv := Ew Z - Z.of_nat h * lin3e93_sweep.p4 (S q) - Z.of_N G in
  0 <= lin3e136_gap.gdead q Iv ->
  exists X : nat, (2 <= X)%nat /\
    Z.of_nat X = Z.of_nat (N.to_nat n + lin3e107_cfold.cl lin3e93_sweep.KE [h] Z) + Ew Z + (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)
                 - 4 * Z.of_nat q - 3 /\
    lin3e50_sweep.rden (FO q tE, lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z), n) (ls 0inf (K ++ lin3d24_leftend.KA))
      ([S0]^^(N.to_nat G) *> r) -[tm]->+
    Barr0 (retS K ([S0]^^(X - 2) *> mk6 *> [S0]^^(6 * Lp (q - 1)) *>
                   trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))).
Proof.
  intros Hq HZ HL H1 Hh HK HV HG Iv Hg.
  assert (HR : lin3e93_sweep.Rep (lin3e93_sweep.KE, [h], q, Iv) Z G).
  { unfold lin3e93_sweep.Rep. split; [intro E0; subst Z; cbn in HL; lia|]. split; [exact HL|].
    split; [cbn [hok]; apply Nat.leb_le; exact Hh|].
    unfold Eh, Iv. rewrite HL, lin3e93_sweep.p4_eq. cbn [hv]. lia. }
  assert (HLv : 12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * lin3e93_sweep.p4 (S q)) by (unfold Iv; lia).
  destruct (lin3e136_gap.death_E h q Iv Z G Hq HR HLv HG Hg (ls 0inf (K ++ lin3d24_leftend.KA)) (N.to_nat n) r) as (X & R1 & EX).
  assert (EX' : Z.of_nat X = Z.of_nat (N.to_nat n + lin3e107_cfold.cl lin3e93_sweep.KE [h] Z) + Ew Z + (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)
                 - 4 * Z.of_nat q - 3) by (unfold Iv in EX; lia).
  assert (HX2 : (2 <= X)%nat) by (pose proof (lin3e93_sweep.p4_eq (S q)) as EP; assert (HP4 : 0 < 4 ^ Z.of_nat (S q)) by (apply Z.pow_pos_nonneg; lia);
      assert (0 <= (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)) by (rewrite EP; nia); lia).
  exists X. split; [exact HX2|]. split; [exact EX'|].
  rewrite (spec_cfgK q h Z n _ _ HZ HL H1 Hh).
  eapply evstep_progress_trans; [exact R1|].
  pose proof (lin3e23_body.ret_run ([2%nat; X] ++ K) (repeat Tp (S (6 * Lp (q - 1))))
     (trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))
     ltac:(constructor; [lia|constructor; [exact HX2|exact HK]]) eq_refl) as R2.
  rewrite lin3e23_body.rs_tl0_rep, lin3e23_body.retS_app in R2. cbn [retS] in R2.
  unfold lin3w_wipe.CHr in R2.
  replace (([2%nat; X] ++ K) ++ lin3d24_leftend.KA) with ([2%nat; X] ++ (K ++ lin3d24_leftend.KA)) in R2 by (rewrite app_assoc; reflexivity).
  rewrite lin3s3_vdesc.ls_app4 in R2.
  pose proof (rs_repP (S (6 * Lp (q - 1))) [] (trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))) as ER.
  rewrite app_nil_r in ER. rewrite ER in R2.
  exact R2.
Qed.
Definition qS (m : nat) : nat := (2 * lp (seqL m) + 5)%nat.
Definition ZL (m : nat) (Fb1 : N) : list ps := if Nat.even m then ZfO (S m) (seqL m) Fb1 else ZfE (seqL m) (FbStop m Fb1).
Definition hL (m : nat) : nat := if Nat.even m then 1%nat else 0%nat.
Definition nsL (m : nat) (Fb1 : N) : N := match specL m Fb1 with Some ((_, _, n), _) => n | None => 0%N end.
Definition a2L (m : nat) (Fb1 : N) : Z :=
  Z.of_N (nsL m Fb1) + Z.of_nat (lin3e107_cfold.cl lin3e93_sweep.KE [hL m] (ZL m Fb1)) + Ew (ZL m Fb1)
  + (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m)) - 4 * Z.of_nat (qS m) - 5.
Definition needL (m : nat) (Fb1 : N) : Z :=
  Ew (ZL m Fb1) + (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m)) + 8 * Z.of_nat (Lp (qS m - 1)) + 8.
Lemma specL_form m Fb1 :
  specL m Fb1 = Some ((FO (qS m) tE, lin3e9_unit.stOf (qS m) (lin3e116_reach.hbOfh (hL m)) (idx (ZL m Fb1)), nsL m Fb1), 4%N) /\
  okG (ZL m Fb1) /\ (1 <= idx (ZL m Fb1))%N /\ length (ZL m Fb1) = qS m.
Proof.
  unfold nsL, ZL, hL, qS, specL. destruct (Nat.even m) eqn:Em.
  - destruct (spec_seq_odd m Em Fb1) as (E & H1 & H2 & H3 & _). rewrite E. cbn [lin3e116_reach.hbOfh Nat.eqb].
    split; [reflexivity|]. split; [exact H1|]. split; [exact H2|exact H3].
  - assert (Ho : Nat.odd m = true) by (unfold Nat.odd; rewrite Em; reflexivity).
    destruct (spec_seq_even m Ho (FbStop m Fb1) (FbStop_real m Fb1 Em)) as (E & H1 & H2 & H3 & _).
    replace (S (S (lp (seqL m))) + lp (seqL m) + 3)%nat with (2 * lp (seqL m) + 5)%nat in E by lia.
    rewrite E. cbn [lin3e116_reach.hbOfh Nat.eqb].
    split; [reflexivity|]. split; [exact H1|]. split; [exact H2|exact H3].
Qed.
Lemma LbotL_pin m Fb1 : LbotL m Fb1 = ls 0inf (map N.to_nat (pinchK m) ++ lin3d24_leftend.KA).
Proof. unfold LbotL. destruct (Nat.even m) eqn:Em; [exact (lin3e91_sweep.leftO m Em)|exact (lin3e91_sweep.leftE m _ Em)]. Qed.
End lin3e140_dth.

Module lin3e140_val.
Import Znumtheory Zpow_facts lin3e106_link lin3k_phi lin3e65_const lin3e65_lock lin3e69_seq lin3e55_off lin3e56_memo lin3e63_step lin3e72_ind
 lin3e74_cyc lin3e69_stop lin3e76_gap lin3e76_odd lin3e36_res lin3e29_chain lin3e71_step lin3e95_odd lin3e95_even lin3e17_any lin3e98_real
 lin3e72_join lin3e76_stop lin3e76_num lin3e96_ind lin3e93_sweep lin3e140_dth.
Local Open Scope Z_scope.
Lemma odd_vnum (P F a aF PF PaF PP Y GKz p : Z) :
  P = 768 * aF + 256 * F -> PP = 768 * PaF + 256 * PF -> 1 <= F -> 5 <= a -> 0 <= aF -> 0 <= PF -> 0 <= PaF -> 4096 * PF <= PP ->
  1000000 <= P -> 1000000 * P <= PP -> a <= P -> p = 46 * a + 12 -> P <= PF ->
  15 * Y = 47040 * PP - 167040 * (16 * PF) + 390 * P - 1044 * (16 * F) + 1920 * a + 624 ->
  5 * GKz = 160 * (1440 * PaF + 828 * PF) + (1440 * aF + 828 * F) - 160 * P - 2020 * a - 668 ->
  24 * p + 60 <= 2 * (4096 * PP) - 8 - 2 * Y.
Proof. intros. lia. Qed.
Theorem val_odd m0 l Fb0 : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l ->
  12 * Z.of_nat (2 * lp l + 5) <= Ew (ZfO m0 l Fb0).
Proof.
  intros Hm Ho HR. set (p := lp l). pose proof HR as (_ & HN & HL & _).
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  destruct (atomsO m0 l Hm Ho HN HL) as (A1 & A2 & A3 & A4 & A5 & A6).
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2. pose proof (lev_pa m0 l Hm HN HL) as Pa. fold p in Pa.
  pose proof (P4_big m0 l Hm HN HL) as PB.
  pose proof (Yodd_val m0 l Hm Ho HR Fb0) as Y15. fold p in Y15.
  pose proof (GK_val m0 l Hm HN HL (lin3e63_step.kOf l - 1)) as GV.
  assert (EK : 16 ^ Z.of_nat (lin3e63_step.kOf l) = 16 * 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)).
  { replace (Z.of_nat (lin3e63_step.kOf l)) with (Z.of_nat (lin3e63_step.kOf l - 1) + 1) by (clear - K2 Y15 p;lia). rewrite Z.pow_add_r by (clear - A1 A3 A4 K2 PB Pa p;lia). change (16 ^ 1) with 16. ring. }
  rewrite EK in *. fold p in A1, A3, A5, PB, Y15, GV.
  set (Y := YsZ p (KfL p) _ _) in *. set (GKz := Z.of_N (GK (m0 + 2) (lin3e63_step.kOf l - 1))) in *.
  set (F := 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)) in *. set (P := 4 ^ Z.of_nat p) in *. set (a := aL m0) in *.
  assert (F1 : 1 <= F) by (unfold F; apply (Z.pow_le_mono_r 16 0); lia).
  assert (PF0 : 0 <= P * F) by (apply Z.mul_nonneg_nonneg; (clear - F F1 P PB;lia)).
  assert (aF0 : 0 <= a * F) by (apply Z.mul_nonneg_nonneg; (clear - A4 F F1 a;lia)).
  assert (PaF0 : 0 <= P * (a * F)) by (apply Z.mul_nonneg_nonneg; (clear - F P PB a aF0;lia)).
  assert (HP : P = 768 * (a * F) + 256 * F) by lia.
  assert (HPP : P * P = 768 * (P * (a * F)) + 256 * (P * F)).
  { transitivity (P * (768 * (a * F) + 256 * F)); [f_equal; exact HP | ring]. }
  assert (HPF : 4096 * (P * F) <= P * P).
  { replace (4096 * (P * F)) with (P * (4096 * F)) by ring. apply Z.mul_le_mono_nonneg_l; (clear - A3 F P PB;lia). }
  assert (HPb : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (HPF1 : P <= P * F) by (rewrite <- (Z.mul_1_r P) at 1; apply Z.mul_le_mono_nonneg_l; (clear - F F1 P PB;lia)).
  pose proof (odd_vnum P F a (a * F) (P * F) (P * (a * F)) (P * P) Y GKz (Z.of_nat p) HP HPP F1 A4 aF0 PF0 PaF0 HPF PB HPb A5 Pa HPF1
              ltac:(clear - F K2 P Y Y15 a;lia) ltac:(clear - F GKz GV K2 P a;lia)) as N1.
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). fold P in QQ.
  assert (EvZ : Ew (ZfO m0 l Fb0) = 2 * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y) by (rewrite <- Ew_Ev, HEv; (clear - Y p;lia)).
  rewrite Q6, QQ in EvZ. rewrite EvZ. lia.
Qed.
Lemma even_vnum (u Fk a aF uF ua uaF uu Y p : Z) :
  u = 768 * aF + 256 * Fk -> uu = 768 * uaF + 256 * uF -> 16384 * uF <= uu -> 50000000 * ua <= uu -> 1000000000 * u <= uu ->
  0 <= uF -> 0 <= ua -> 1000000000 <= u -> 16384 * Fk <= u -> 50000000 * a <= u -> 65536 <= Fk -> 21 <= a -> 0 <= aF -> p = 46 * a + 12 ->
  15 * Y = 61440 * uu - 171048960 * uF - 1382400 * ua - 448800 * u - 1069056 * Fk - 6720 * a - 2184 ->
  24 * p + 60 <= 4096 * (16 * uu) - 8 - 2 * Y.
Proof. intros. lia. Qed.
Theorem val_even m0 l Fb : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  12 * Z.of_nat (2 * lp l + 5) <= Ew (ZfE l Fb).
Proof.
  intros Hm He HR HF. set (p := lp l). pose proof HR as (_ & HN & HL & _).
  assert (Hm1 : (1 <= m0)%nat) by lia.
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  destruct (atoms m0 l Hm He HN HL) as (A1 & _ & _ & A4 & A5 & _ & A7 & A8 & A9 & _).
  destruct (bnds m0 l Hm He HN HL) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15. fold p in Y15.
  fold p in A1, A5, A9, B1, B2, B3, B4, B5, B6, B7, B8, B9.
  set (Y := YF (S (S p)) p _ _) in *.
  set (Fk := 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)) in *. set (u := 4 ^ Z.of_nat (p - 1)) in *. set (a := aL m0) in *.
  assert (aF0 : 0 <= a * Fk) by (apply Z.mul_nonneg_nonneg; (clear - A7 A8 Fk a;lia)).
  pose proof (even_vnum u Fk a (a * Fk) (u * Fk) (u * a) (u * (a * Fk)) (u * u) Y (Z.of_nat p) A5 ltac:(clear - A4 A5 A7 A8 A9 B7 Fk Y Y15 a p u;lia) B1 B2 B3 B4 B5 B6 B8 B9 A7 A8 aF0 A9
              ltac:(clear - A4 A5 A7 A8 A9 Fk Y Y15 a p u;lia)) as N1.
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). rewrite A1 in QQ.
  assert (EvZ : Ew (ZfE l Fb) = 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y) by (rewrite <- Ew_Ev, HEv; (clear - Y p;lia)).
  rewrite Q6, QQ in EvZ. rewrite EvZ. clear - N1 Y p u;lia.
Qed.
Theorem valL m Fb1 : 12 * Z.of_nat (qS m) <= Ew (ZL m Fb1).
Proof.
  unfold qS, ZL. destruct (Nat.even m) eqn:Em.
  - exact (val_odd (S m) (seqL m) Fb1 ltac:(lia) ltac:(rewrite Nat.odd_succ; exact Em) (memo_seq_closed m)).
  - assert (Ho : Nat.odd m = true) by (unfold Nat.odd; rewrite Em; reflexivity).
    exact (val_even (S m) (seqL m) (FbStop m Fb1) (proj1 (n_ev m Ho)) (proj2 (n_ev m Ho)) (memo_seq_closed m) (FbStop_real m Fb1 Em)).
Qed.
Theorem needL_ub m Fb1 : needL m Fb1 <= 2 * 4 ^ Z.of_nat (S (qS m)) + 8 * Z.of_nat (Lp (qS m - 1)) + 4.
Proof.
  unfold needL. destruct (specL_form m Fb1) as (_ & _ & _ & HL).
  pose proof (Ew_ub (ZL m Fb1)) as HU. rewrite HL in HU. rewrite lin3e93_sweep.p4_eq.
  assert (HP4 : 0 < 4 ^ Z.of_nat (S (qS m))) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh : (hL m <= 1)%nat) by (unfold hL; destruct (Nat.even m); lia).
  assert ((1 - Z.of_nat (hL m)) * 4 ^ Z.of_nat (S (qS m)) <= 4 ^ Z.of_nat (S (qS m))) by nia.
  lia.
Qed.
End lin3e140_val.

Module lin3e140_gap.
Import lin3e16_turn Znumtheory Zpow_facts lin3k_phi lin3e16_child lin3e35_kap lin3e35_cst lin3e72_ind lin3e76_gap lin3e35_hcr lin3e36_res lin3e36_resK
 lin3e21_res lin3e95_end lin3e72_join lin3e96_ind lin3e93_sweep lin3b1_jump lin3e137_end lin3e140_dth lin3e140_val.
Local Open Scope Z_scope.
Lemma pow2_lin n : (40 <= n)%nat -> 1000000000 * Z.of_nat n <= 2 ^ Z.of_nat n.
Proof.
  induction 1 as [|n Hn IH]; [vm_compute; discriminate|].
  replace (Z.of_nat (S n)) with (Z.succ (Z.of_nat n)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma Ai_le i : (Z.of_N (lin3e36_res.Ai i) + 1 <= 16 ^ Z.of_nat i).
Proof.
  induction i as [|i IH]; [cbn; lia|]. cbn [lin3e36_res.Ai].
  replace (Z.of_nat (S i)) with (Z.succ (Z.of_nat i)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma gap_num (W WW F x g kc kp c1 l P0 Lq A B : Z) :
  F = 4 * WW -> 1000000000 * W <= WW -> 1000000000 * (P0 + 1) <= W -> 487 <= P0 -> P0 = 23 * l + 4 ->
  6 * P0 <= kc -> kc <= 7 * P0 + 15 -> kp = 3 * kc - 12 * (P0 + 1) - 28 ->
  c1 = 20 * W + 1010 * l + 326 - 5 * (2 * P0 + 2 + kc) ->
  3 * x = 2 * g + kc + 2 * P0 + 2 -> 0 <= g -> 16 * g <= WW + W + 976 -> 3 * Lq + 1 = F ->
  A = 44 * F - 2610 * x - 180 * c1 + 60 * kc - 30 * kp - 240 * (P0 + 3) + 140 ->
  B = - 240 * (P0 + 3) - 254 + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 120 * P0 + 700 ->
  1000 <= A <= 50 * F /\ 0 <= B <= 100 * F /\ 1000000 * (P0 + 1) <= F /\ 30 * (2 * (4 * F) + 8 * Lq + 4 + 12 * (P0 + 2)) <= 1000 * F.
Proof. intros. lia. Qed.
(* the size of the final gap; gapL below, lin3e196_room.train_room and lin3e456_cap.gap_cap read it off *)
Theorem gap_form m : let ka := (S m + 2)%nat in let P0 := Z.of_nat (P0K ka) in let Lq := Z.of_nat (Lp (S (P0K ka))) in exists F A B,
  qS m = (P0K ka + 2)%nat /\ L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
      (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) = F * A + B /\
  4 ^ Z.of_nat (S (P0K ka + 2)) = 4 * F /\ 3 * Lq + 1 = F /\
  1000 <= A <= 50 * F /\ 0 <= B <= 100 * F /\ 1000000 * (P0 + 1) <= F /\ 30 * (2 * (4 * F) + 8 * Lq + 4 + 12 * (P0 + 2)) <= 1000 * F.
Proof.
  intros ka.
  assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  destruct (fitsL m) as [[_ HF] H4]. fold ka in HF.
  assert (HF1 : fitsK ka (nnL m - 1)) by (split; lia).
  destruct (last_chunk_nums ka (nnL m - 1) Hk HF1) as [E3 _]. cbv zeta in E3.
  set (x := Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) in *.
  set (i := (i0K ka + (nnL m - 1))%nat) in *.
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) HN HL) as EP. fold ka in EP.
  assert (Eq : qS m = (P0K ka + 2)%nat) by (unfold qS; lia).
  pose proof (lin3e35_cst.P0_ge ka Hk) as HP0.
  pose proof (lin3e35_hcr.c1Z_K ka Hk (kcK ka)) as Ec1.
  pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)) as ElK.
  pose proof (lin3e35_hcr.pow4_L (S (P0K ka))) as EL4. rewrite LpN_eq, nat_N_Z in EL4.
  set (W := 2 ^ Z.of_nat (PbK ka)) in *.
  assert (EF : FF (P0K ka) = 4 * (W * W)).
  { unfold FF, W, PbK. replace (Z.of_nat (P0K ka + 2)) with (1 + Z.of_nat (S (P0K ka))) by lia.
    rewrite Z.pow_add_r by lia. change (4 ^ 1) with 4. f_equal.
    change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by (first [clear - HP0 ka; lia | clear; lia | lia]). rewrite <- Z.pow_add_r by (clear - HP0 ka; lia). f_equal. lia. }
  assert (EF4 : 4 ^ Z.of_nat (S (S (P0K ka))) = FF (P0K ka)) by (unfold FF; f_equal; lia).
  assert (E4q : 4 ^ Z.of_nat (S (P0K ka + 2)) = 4 * FF (P0K ka)).
  { unfold FF. replace (Z.of_nat (S (P0K ka + 2))) with (Z.succ (Z.of_nat (P0K ka + 2))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (HW9 : 1000000000 * (Z.of_nat (P0K ka) + 1) <= W).
  { pose proof (pow2_lin (PbK ka) ltac:(unfold PbK; (clear - HP0 ka;lia))) as H. unfold PbK in *. fold W in H. lia. }
  assert (HWW : 1000000000 * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; (clear - EP H4 HP0 HW9 W ka; lia)).
  assert (Hka : Z.of_nat ka < 4 ^ Z.of_nat ka) by (apply Z.pow_gt_lin_r; (first [clear - Hk ka; lia | clear; lia | lia])).
  assert (EP0 : Z.of_nat (P0K ka) = 23 * Z.of_N (lK ka) + 4) by (unfold P0K; (clear - ka; lia)).
  assert (Hkc : 6 * Z.of_nat (P0K ka) <= kcK ka /\ kcK ka <= 7 * Z.of_nat (P0K ka) + 15).
  { unfold kcK. pose proof (Nat.Div0.div_le_upper_bound (ka - 3) 2 ka ltac:(clear - H4 HP0 ka;lia)).
    pose proof (Nat.Div0.div_le_upper_bound ka 2 ka ltac:(lia)). destruct (Nat.odd ka); (first [clear - EP EP0 ElK H H0 H4 HP0 Hka ka; lia | clear - EP EP0 ElK H H4 HP0 Hka ka; lia | clear - EP EP0 ElK H0 H4 HP0 Hka ka; lia | lia]). }
  set (g := Z.of_N (GK ka i)) in *.
  set (cz := Z.of_N (cK ka)). set (S16 := 16 ^ Z.of_nat i).
  assert (HS16 : 0 < S16) by (unfold S16; apply Z.pow_pos_nonneg; (first [clear - i; lia | clear; lia | lia])).
  assert (Hcz : 0 <= cz /\ cz <= 126 * 4 ^ Z.of_nat ka).
  { unfold cz, cK, uK. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 348) with 348. change (Z.of_N 120) with 120. change (Z.of_N 4) with 4.
    assert (64 <= 4 ^ Z.of_nat ka) by (change 64 with (4 ^ 3); apply Z.pow_le_mono_r; (first [clear - Hk ka; lia | clear; lia | lia])). lia. }
  assert (HWp : 4096 * (4 ^ Z.of_nat ka * S16) <= W).
  { unfold W, S16. apply Z.le_trans with (2 ^ Z.of_nat (4 * (i0K ka + nnL m) + 2 * ka + 8)); [|apply Z.pow_le_mono_r; (first [clear - HF ka; lia | clear; lia | lia])].
    replace (Z.of_nat (4 * (i0K ka + nnL m) + 2 * ka + 8)) with (12 + (2 * Z.of_nat ka + 4 * Z.of_nat i)) by (unfold i; lia).
    rewrite !Z.pow_add_r, !Z.pow_mul_r by (first [clear - H4 HP0 Hk i ka; lia | clear; lia | clear - H4 HP0 i ka; lia | clear - H4 HP0 ka; lia | clear - Hk ka; lia | clear - i; lia | lia]). change (2 ^ 12) with 4096. change (2 ^ 2) with 4. change (2 ^ 4) with 16. lia. }
  assert (HcS : 32 * (cz * S16) <= W).
  { apply Z.le_trans with (32 * (126 * 4 ^ Z.of_nat ka * S16)); [apply Z.mul_le_mono_nonneg_l; [lia|apply Z.mul_le_mono_nonneg_r; (first [clear - HS16 Hcz S16 cz ka; lia | clear - HS16 S16; lia | clear - Hcz cz ka; lia | lia])]|].
    assert (0 <= 4 ^ Z.of_nat ka * S16) by (apply Z.mul_nonneg_nonneg; (first [clear - H4 HP0 HS16 S16 ka; lia | clear - H4 HP0 ka; lia | clear - HS16 S16; lia | lia])). clear - H4 HP0 HWp S16 W ka;lia. }
  assert (HcS0 : 0 <= cz * S16) by (apply Z.mul_nonneg_nonneg; (first [clear - HS16 Hcz S16 cz ka; lia | clear - Hcz cz ka; lia | clear - HS16 S16; lia | lia])).
  assert (HcA : Z.of_N (cK ka * lin3e36_res.Ai i) <= cz * S16).
  { rewrite N2Z.inj_mul. fold cz. apply Z.mul_le_mono_nonneg_l; [(clear - Hcz cz ka;lia)|]. pose proof (Ai_le i). fold S16 in H. clear - H S16 i;lia. }
  assert (Hg : 0 <= g /\ g <= 2 * (cz * S16 * W) + cz * S16 + 61).
  { split; [unfold g; lia|]. unfold g, GK.
    assert (E1 : Z.of_N (2 * cK ka * 2 ^ N.of_nat (PbK ka) * 16 ^ N.of_nat i) = 2 * (cz * S16 * W)).
    { rewrite !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z. change (Z.of_N 2) with 2. change (Z.of_N 16) with 16. unfold cz, W, S16. ring. }
    set (t1 := (2 * cK ka * 2 ^ N.of_nat (PbK ka) * 16 ^ N.of_nat i)%N) in *.
    set (t2 := (cK ka * lin3e36_res.Ai i)%N) in *. (clear - E1 EP EP0 ElK H4 HP0 HS16 HWp HcA Hcz S16 W cz i ka t1 t2; lia). }
  assert (HcSW : 32 * (cz * S16 * W) <= W * W).
  { replace (32 * (cz * S16 * W)) with (32 * (cz * S16) * W) by ring. apply Z.mul_le_mono_nonneg_r; (first [clear - EF EF4 EL4 EP EP0 ElK H4 HP0 HS16 HWW HWp HcS S16 W cz i ka; lia | clear - EF EF4 EL4 EP EP0 ElK H4 HP0 HS16 HWW HWp S16 W i ka; lia | clear - HcS S16 W cz; lia | lia]). }
  assert (Hg16 : 16 * g <= W * W + W + 976) by (clear - EP EP0 ElK H4 HP0 HS16 HWp HcS HcSW Hg S16 W cz g i ka;lia).
  rewrite Ec1. fold W.
  set (F := FF (P0K ka)) in *. set (P0 := Z.of_nat (P0K ka)) in *. set (l := Z.of_N (lK ka)) in *. set (kc := kcK ka) in *.
  set (c1 := 20 * W + 1010 * l + 326 - 5 * (2 * P0 + 2 + kc)) in *.
  set (kp := kpZ (P0K ka) kc) in *.
  set (A := 44 * F - 2610 * x - 180 * c1 + 60 * kc - 30 * kp - 240 * (P0 + 3) + 140).
  set (B := - 240 * (P0 + 3) - 254 + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 120 * P0 + 700).
  assert (ELAB : L30 (P0K ka) c1 kp kc x = F * A + B).
  { unfold L30, PO30, CD15. fold F P0. unfold A, B. ring. }
  assert (Ekp : kp = 3 * kc - 12 * (P0 + 1) - 28) by (unfold kp, kpZ, P0; lia).
  exists F, A, B. split; [exact Eq|]. split; [exact ELAB|]. split; [exact E4q|].
  assert (E3L : 3 * Z.of_nat (Lp (S (P0K ka))) + 1 = F) by (clear - EF4 EL4 F H4 HP0 ka;lia). split; [exact E3L|].
  exact (gap_num W (W * W) F x g kc kp c1 l P0 _ A B EF HWW HW9 ltac:(unfold P0; (clear - HP0 ka;lia)) EP0
              (proj1 Hkc) (proj2 Hkc) Ekp eq_refl ltac:(unfold P0; (clear - E3 H4 HP0 P0 g ka kc x;lia)) (proj1 Hg) Hg16 E3L eq_refl eq_refl).
Qed.
Theorem gapL m Fb1 (X0 : N) :
  let ka := (S m + 2)%nat in
  30 * (Z.of_N X0 - 6) = L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
                           (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) ->
  needL m Fb1 + 12 * Z.of_nat (qS m) <= Z.of_N X0 - 6.
Proof.
  intros ka EL. destruct (gap_form m) as (F & A & B & Eq & E & E4 & E3 & HA & HB & HP & HN). fold ka in Eq, E, E4, E3, HP, HN.
  pose proof (needL_ub m Fb1) as HU. rewrite Eq in *. replace (P0K ka + 2 - 1)%nat with (S (P0K ka)) in HU by lia. rewrite E4 in HU. rewrite E in EL.
  pose proof (Z.mul_le_mono_nonneg_l 1000 A F ltac:(lia) (proj1 HA)). lia.
Qed.
Definition gd2L (m : nat) (Fb1 : N) : Z :=
  let ka := (S m + 2)%nat in
  L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
      (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) / 30 - needL m Fb1.
Theorem a2L_lb m Fb1 : 8 * Z.of_nat (qS m) - 5 <= a2L m Fb1.
Proof.
  unfold a2L. pose proof (valL m Fb1) as HV.
  pose proof (lin3e93_sweep.p4_eq (S (qS m))) as EP.
  assert (HP4 : 0 < 4 ^ Z.of_nat (S (qS m))) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh : (hL m <= 1)%nat) by (unfold hL; destruct (Nat.even m); lia).
  assert (0 <= (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m))) by (rewrite EP; nia).
  lia.
Qed.
End lin3e140_gap.

Module lin3e82_step.
Import lin3e17_any.
Local Open Scope N_scope.
Lemma Ew_4 w : exists z, Ew w = (4 * z)%Z.
Proof.
  induction w as [|x v [z IH]]; [exists 0%Z; reflexivity|]. cbn [Ew]. rewrite p4S, IH.
  exists (edg x * 4 ^ Z.of_nat (length v) + z)%Z. ring.
Qed.
End lin3e82_step.

Module lin3e196_num.
Import lin3k_phi lin3b1_jump lin3e16_child lin3e65_const lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e84_seq lin3e76_num
 lin3e76_stop lin3e95_end lin3e96_ind lin3e106_ev lin3e106_link lin3e136_gap lin3e140_dth lin3e82_step lin3e82_word lin3e93_sweep lin3e17_any
 lin3e72_join.
Local Open Scope Z_scope.
Definition sizeC m := (4 * lp (seqL m) + 11)%nat.
Definition scale m := FF (2 * lp (seqL m) + 4).
Definition landing m b := tAS m - eAz (S (S m)) - a2L m b - 2
                            - 4 ^ Z.of_nat (S (sizeC m)) - 3 * Z.of_nat (sizeC m) - 3.
Lemma scale_square m : 4 ^ Z.of_nat (S (sizeC m)) = scale m ^ 2.
Proof. unfold scale, FF, sizeC. rewrite <- Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma scale_q m : 4 ^ Z.of_nat (S (qS m)) = scale m.
Proof. unfold scale, FF, qS. f_equal. lia. Qed.
Section Even.
Variables (m : nat) (b : N).
Hypothesis Ho : Nat.odd m = true.
Local Notation l := (seqL m).
Local Notation F := (scale m).
Local Notation Fb := (FbStop m b).
Lemma a2_even_form :
  a2L m b = KspE (S m) l + 2 * Z.of_nat (qS m) + 6 + Ew (ZL m b) + F.
Proof.
  assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (FbStop_real m b E) as HF.
  pose proof (ksp_even (S m) l Hm He (memo_seq_closed m) Fb HF) as EK.
  destruct (spec_seq_even m Ho Fb HF) as (ES & _ & _ & EL & _).
  unfold a2L. rewrite lin3e93_sweep.p4_eq, scale_q.
  unfold ZL, hL, nsL, specL. rewrite E, ES.
  rewrite cl_P by (try discriminate; reflexivity). rewrite EL.
  change (hc [0%nat]) with 3%nat. change (tlen (kT KE)) with 0%nat.
  change (1 - Z.of_nat 0) with 1. rewrite Z.mul_1_l. unfold qS.
  lia.
Qed.
Lemma a2_even_bound : a2L m b <= 3 * F /\ a2L m b mod 4 = 0.
Proof.
  assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  destruct (EV_mod4 (S m) l Hm He HR Fb HF) as [EV _].
  destruct (lin3e76_num.atoms (S m) l Hm He HN HL) as (_ & EQ & _).
  destruct (EV_bds (S m) l Hm He HN HL) as (_ & E1 & _).
  destruct (factsE (S m) l Hm He HN HL) as (P & A & L & _ & _ & Z1 & _ & _ & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ.
  destruct (specL_form m b) as (_ & _ & _ & EL).
  pose proof (Ew_ub (ZL m b)) as V. rewrite EL, scale_q in V.
  destruct (Ew_4 (ZL m b)) as [v Ev].
  rewrite a2_even_form. unfold KspE, qS. split; lia.
Qed.
End Even.
Lemma large_counter (F p z a L V T : Z) :
  21 <= a -> p = 46*a+12 -> 15*p <= L -> 3*L+1 <= F ->
  -61*L-1540*a-480 <= 10*z -> 0 <= V ->
  15*T = 22*F^2 - 120*(2*p+4+3)*(F+1) - 127 - 30*F*(80*a+28-8*p-30)
        + 5*(3*(64*z+416*L+8888*a+2714) + 3*(V-80*a-26) + 2*F+60*p+238)+90 ->
  F^2 + 10*F <= T.
Proof.
  intros. assert (A : 120*(2*p+4+3)*(F+1) <= 6*F*(F+1)).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (B : 30*F*(80*a+28-8*p-30) <= 30*F*0) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (C : 500*F <= F*F) by (apply Z.mul_le_mono_nonneg_r; lia).
  replace (6*F*(F+1)) with (6*F^2+6*F) in A by ring.
  replace (F*F) with (F^2) in C by ring. lia.
Qed.
Theorem landing_bound m b : Nat.odd m = true ->
  100 * Z.of_nat (sizeC m) + 100 <= scale m /\
  scale m <= landing m b /\ landing m b mod 4 = 0.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  pose proof (tA_mod4 (S m) (seqL m) Hm He HR _ HF) as M.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & _ & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (LB : scale m ^ 2 + 10 * scale m <= tAzE (seqL m)).
  { eapply large_counter; [exact A|exact P|exact L|lia|exact Z0| |exact ET]. clear - ET FQ M P Q0 V Z0 Z1;lia. }
  destruct (a2_even_bound m b Ho) as [UB R].
  unfold landing. rewrite scale_square, (tAS_oddm m E).
  assert (AM : aL (S (S m)) mod 4 = 1) by (unfold aL; cbn [Lp]; (clear - FQ Q0 Z0 Z1;lia)).
  assert (FM : scale m ^ 2 mod 4 = 0).
  { rewrite FQ. replace ((4096 * 16 ^ Z.of_nat (lp (seqL m))) ^ 2) with
      (4 * (4194304 * (16 ^ Z.of_nat (lp (seqL m))) ^ 2)) by ring. lia. }
  unfold sizeC, eAz. split; [lia|]. split.
  - assert (0 <= aL (S (S m))) by (unfold aL; (clear;lia)). clear - AM FQ H L LB M P Q0 R UB Z0 Z1;lia.
  - clear - M R AM FM. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. lia.
Qed.
End lin3e196_num.

Module lin3e196_level.
Import lin3e56_memo lin3e63_step lin3e70_chk lin3e70_step lin3e72_join lin3e72_ind lin3e72_climb lin3e76_stop lin3e84_even lin3e84_seq lin3e140_dth
 lin3e140_val.
Local Open Scope Z_scope.
Lemma head_zero_room m b : Nat.odd m = true ->
  4096 * 16 ^ Z.of_nat (lp (seqL m)) <= a2L m b.
Proof.
  intro H. assert (E : Nat.even m = false) by (unfold Nat.odd in H; now apply negb_true_iff).
  pose proof (valL m b) as V.
  unfold a2L. unfold hL. rewrite E, lin3e93_sweep.p4_eq.
  replace (1 - Z.of_nat 0) with 1 by reflexivity. rewrite Z.mul_1_l.
  unfold qS in *. replace (S (2 * lp (seqL m) + 5)) with (2 * lp (seqL m) + 6)%nat by lia.
  rewrite p16_4, (proj1 (proj2 (lin3e98_real.pw_split _))). lia.
Qed.
End lin3e196_level.

Module lin3e196_root.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_seeds lin3d18_frame lin3d24_leftend lin3d38_level0 lin3e16_child
 lin3e23_body lin3e25_body lin3e67_pre lin3e69_seq lin3e56_memo lin3e67_step lin3e72_run lin3e72_ind lin3e72_join lin3e72_climb lin3e84_seq
 lin3e101_root lin3e196_level lin3e140_dth.
Local Open Scope Z_scope.
Definition ChildAt (m : nat) (b : N) (X : side) (s : Q * tape) :=
  let P := S (lp (seqL (S m))) in
  exists sf nf gf, (sf <= 2 * Lp P)%nat /\
    UO P lin3t_round.t1 sf - Z.of_nat gf = tAS m - eAz (S (S m)) - a2L m b - 2 /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS m /\
    s -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK m) ++ KA)) nf (enc (phiO P sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> X).
Theorem pinch_child m b X : Nat.odd m = true -> Fin X ->
  ChildAt m b X (Barr0 (retS (map N.to_nat (pinchK m))
     ([S0]^^(Z.to_nat (a2L m b)) *> mk6 *> X))).
Proof.
  intros H HX. assert (E : Nat.even m = false) by (unfold Nat.odd in H; now apply negb_true_iff).
  pose proof (head_zero_room m b H) as H0.
  pose proof (Z.pow_pos_nonneg 16 (Z.of_nat (lp (seqL m))) ltac:(lia) ltac:(lia)).
  assert (F : FF (2 * lp (seqL m) + 4) <= Z.of_N (Z.to_N (a2L m b)) + 2).
  { unfold FF. replace (2 * lp (seqL m) + 4 + 2)%nat with (2 * lp (seqL m) + 6)%nat by lia.
    rewrite (proj1 (proj2 (lin3e98_real.pw_split _))), <- p16_4. lia. }
  destruct (child_short m (Z.to_N (a2L m b)) O X E F HX) as (sf & nf & gf & B & C & D & R).
  rewrite Z_N_nat in R. exists sf,nf,gf. split; [exact B|]. split; [lia|]. split; assumption.
Qed.
End lin3e196_root.

Module lin3e196_contact.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3e16_child lin3s7_blk lin3e15_psi
 lin3e69_seq lin3e56_memo lin3e72_ind lin3e72_join lin3e65_child lin3e84_seq lin3e69_lci lin3e9_unit lin3e17_any lin3e82_word lin3e93_sweep
 lin3e101_land lin3e116_reach lin3e122_dig lin3e136_gap lin3e196_num lin3e196_root.
Local Open Scope Z_scope.
Lemma c_zero m : cO (sizeC m) 0 = 7 * Z.of_nat (sizeC m) + 12.
Proof.
  pose proof (memo_seq_closed m) as (_ & HN & HL & _).
  destruct (stats (S m) _ (lev_p (S m) (seqL m) ltac:(lia) HN HL)) as (_ & _ & _ & EK & _).
  rewrite cO0_k. unfold k1, sizeC. rewrite EK. lia.
Qed.
Lemma upper_region P sf : (sf <= 2 * Lp P)%nat ->
  4 ^ Z.of_nat (S P) + 3 + cO P 0 <= UO P t1 sf ->
  exists W, okG W /\ length W = P /\ (1 <= idx W)%N /\
    N.to_nat (stOf P true (idx W)) = sf.
Proof.
  intros Hs H.
  rewrite UO_psi, psiO_cells in H by exact Hs.
  pose proof (lin3e17_law.LpN_Z P) as L. rewrite LpN_eq in L.
  assert (Hc : 0 <= cO P (N.of_nat sf)) by (unfold cO; lia).
  set (r := (N.of_nat sf - LpN P - 1)%N).
  assert (Hr : (1 <= r < LpN P)%N) by (unfold r; rewrite LpN_eq; lia).
  exists (blkN P r). split; [apply blk_okG; lia|]. split; [apply blkN_length|].
  rewrite idx_blkN by lia. split; [lia|].
  change (N.to_nat (r + (LpN P + 1)) = sf). unfold r.
  rewrite LpN_eq. lia.
Qed.
Definition initialC m b : sst := (K1, [0%nat], sizeC m, landing m b).
Theorem child_rep m b X s : Nat.odd m = true -> ChildAt m b X s ->
  exists W n G, Rep (initialC m b) W G /\ okG W /\
    Z.of_nat n + 3 * Z.of_N (stOf (sizeC m) true (idx W)) + 6 = tAS m /\
    s -[tm]->+ cfgS (initialC m b) W (ls 0inf (map N.to_nat (pinchK m) ++ KA))
        n ([S0]^^(N.to_nat G) *> mk6 *> X).
Proof.
  intros H (sf & nf & gf & S1 & U & C & R).
  assert (EP : S (lp (seqL (S m))) = sizeC m) by (unfold sizeC; rewrite lp_S; lia).
  rewrite EP in S1, U, R.
  destruct (landing_bound m b H) as (F & I & _).
  unfold landing in I. pose proof (c_zero m) as E.
  destruct (upper_region _ sf S1 ltac:(lia)) as (W & HG & HL & HW & ES).
  destruct (UO_word _ true W HG HL HW) as (_ & _ & EU & _). rewrite ES, Kc_hb, E in EU.
  exists W,nf,(N.of_nat gf). split.
  - unfold initialC, Rep. split.
    + intro D. rewrite D in HL. unfold sizeC in HL. cbn [length] in HL. lia.
    + split; [exact HL|]. split; [reflexivity|].
      unfold Eh, landing. cbn [hv]. rewrite <- Ew_Ev, HL. lia.
  - split; [exact HG|]. split; [lia|].
    unfold initialC, cfgS. rewrite cfgK_P by discriminate. cbn [kT].
    destruct (regP_phiO _ 0 _ HG HL HW ltac:(lia)) as [ER _].
    change (hbOfh 0) with true in ER. rewrite ER, ES, Nat2N.id. exact R.
Qed.
End lin3e196_contact.

Module lin3e196_room.
Import lin3k_phi lin3e16_child lin3e35_kap lin3e35_cst lin3e72_ind lin3e76_gap lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e95_end
 lin3e72_join lin3e96_ind lin3b1_jump lin3e137_end lin3e140_dth lin3e140_val lin3e16_turn lin3e140_gap.
Local Open Scope Z_scope.
Theorem train_room m b : 128 * Z.of_nat (qS m) + 128 <= gd2L m b.
Proof.
  unfold gd2L. cbv zeta. set (ka := (S m + 2)%nat). destruct (gap_form m) as (F & A & B & Eq & E & E4 & E3 & HA & HB & HP & HN). fold ka in Eq, E, E4, E3, HP, HN.
  pose proof (needL_ub m b) as HU. rewrite Eq in *. replace (P0K ka + 2 - 1)%nat with (S (P0K ka)) in HU by lia. rewrite E4 in HU. rewrite E.
  pose proof (Z.mul_le_mono_nonneg_l 1000 A F ltac:(lia) (proj1 HA)). lia.
Qed.
End lin3e196_room.

Module lin3e196_train.
Import lin3r_rules lin3r_round lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e51_sweepv lin3e93_sweep lin3e84_seq lin3e107_sweep lin3e107_cfold
 lin3e9_unit lin3e17_val lin3d24_leftend lin3e56_memo lin3e72_ind lin3e116_abs lin3e140_dth lin3e140_gap lin3e196_num lin3e196_room lin3e196_contact.
Local Open Scope Z_scope.
Definition shortP m := (2 * lp (seqL m) + 3)%nat.
Definition dead m b := OT (dtsN (S (S (shortP m)))) (Z.to_N (gd2L m b)).
Definition sweptI m b :=
  64 * trv (S (shortP m)) (I1of (landing m b) (shortP m)) + 152 - gd2L m b.
Definition sweptC m b : sst :=
  (KV, [0%nat], (3 + (S (shortP m) + S (sizeC m)))%nat, sweptI m b).
Lemma train_even m b : Nat.odd m = true ->
  StepOKC (initialC m b) (fun r => objsV [dead m b] r) (olen1 (dead m b)) (sweptC m b).
Proof.
  intro H. destruct (landing_bound m b H) as (M & I & R).
  pose proof (train_room m b) as HG.
  assert (Q : qS m = S (S (shortP m))) by (unfold shortP, qS; lia).
  assert (P : sizeC m = (2*qS m+1)%nat) by (unfold sizeC,qS; lia).
  assert (F : scale m = 4 * 4 ^ Z.of_nat (S (S (shortP m)))).
  { rewrite <- scale_q, <- Q, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  assert (D : 4 ^ Z.of_nat (S (S (shortP m))) = 4 * 4 ^ Z.of_nat (S (shortP m))).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  apply vobjXC_ok. unfold initialC, dead, sweptC, sweptI.
  change (vobjX ?s (OT ?a ?b)) with (vobj s (OT a b)).
  pose proof (absorb_T [0%nat] (sizeC m) (landing m b) (shortP m) (Z.to_N (gd2L m b))) as A.
  rewrite Z2N.id in A by lia. apply A.
  - assert (B : bres (landing m b) = O) by (unfold bres; rewrite Z_mod_zero_opp_full by exact R; reflexivity).
    rewrite B. reflexivity.
  - unfold lval. change (hv [0%nat]) with 0. lia.
  - unfold lval, I1of. change (hv [0%nat]) with 0. lia.
  - lia.
Qed.
Import lin3e67_step lin3e136_gap.
Definition budget m b := eAz (S (S m)) + a2L m b + 7 * Z.of_nat (sizeC m) + 9.
Lemma entry_total m b W n G :
  Rep (initialC m b) W G -> okG W ->
  Z.of_nat n + 3 * Z.of_N (stOf (sizeC m) true (idx W)) + 6 = tAS m ->
  Z.of_nat (n + clS (initialC m b) W + N.to_nat G) = budget m b.
Proof.
  intros (_ & HL & _ & EI) HG E.
  pose proof (idx3 W (proj1 (okG_blk W HG))) as EV.
  rewrite Ew_Ev, HL in EV.
  change (stOf (sizeC m) true (idx W)) with (idx W + (LpN (sizeC m) + 1))%N in E.
  pose proof (lin3e17_law.LpN_Z (sizeC m)) as L.
  unfold initialC, clS. rewrite cl_P by (try discriminate; reflexivity).
  change (hc [0%nat]) with 3%nat. change (tlen (kT K1)) with 1%nat.
  unfold Eh, landing in EI. change (hv [0%nat]) with 0 in EI.
  unfold budget. lia.
Qed.
Definition Swept m b X s := exists W G n, Rep (sweptC m b) W G /\
  Z.of_nat (n + clS (sweptC m b) W + N.to_nat G) =
      budget m b + Z.of_nat (olen1 (dead m b)) /\
  s -[tm]->+ cfgS (sweptC m b) W (ls 0inf (map N.to_nat (pinchK m) ++ KA))
                  n ([S0]^^(N.to_nat G) *> X).
End lin3e196_train.

Module lin3e332_fast.
Import lin3e83_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition shift x n := if n <? 0 then 0 else Z.shiftl x n.
Lemma shift_ok x n : shift x n=x*p2 n.
Proof.
 unfold shift. rewrite p2_pow. destruct (n <? 0) eqn:H.
 - apply Z.ltb_lt in H. rewrite Z.pow_neg_r by lia. ring.
 - apply Z.ltb_ge in H. now rewrite Z.shiftl_mul_pow2.
Qed.
Definition quick ka i j :=
 let p:=pK ka in
 let u:=Z.of_nat (j-2) in
 let y:=shift (1479*cqK ka*1021^u) (4*Z.of_nat i-6-8*u) in
 p2 (4*p+9)+3*p2 (p+3) -
 (shift (15*y) (3*p+7)+shift (3*y) (2*p+5)-shift y (p+2)) +
 (320*uK ka+103+y)/5.
Lemma quick_eq ka i j : quick ka i j=tokJ ka i j.
Proof. unfold quick,tokJ,Yq,Bq. cbv zeta. rewrite !shift_ok. ring. Qed.
End lin3e332_fast.

Module lin3e332_schedule.
Import lin3e35_kap lin3e37_lean lin3e108_l1s lin3e94_trunc lin3e332_fast.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition send ka i j := Z.to_N (quick ka i j-2).
Definition drop ka i n G k :=
 map (send ka i) (seq (2+k) (n-k)) ++ skipn (k-n) [G].
Lemma drop_ok ka i n G k : drop ka i n G k = skipn k (GsT ka i n G).
Proof.
 unfold drop,GsT. rewrite skipn_app,length_map,length_seq,skipn_map,skipn_seq94.
 unfold send. f_equal. apply map_ext. intro j. now rewrite quick_eq.
Qed.
Definition short_unit ka i n m k G :=
 let t:=quick ka (i+2) (m+3) in
 let rest:=drop ka i n G (S m) in
 OLean k (PK ka-k-1) (Z.to_N t)
   (Z.to_N (Z.of_N (hd 0%N rest)-4*((t-14)/3)-12)) (tl rest).
Lemma head_drop {A} (l:list A) k x :
 hd x (skipn k l)=nth k l x /\ tl (skipn k l)=skipn (S k) l.
Proof.
 revert l. induction k as [|k IH]; intros [|a l]; try (split;reflexivity). apply IH.
Qed.
Lemma short_ok ka i n m k G : short_unit ka i n m k G = leanT ka i n m k G.
Proof.
 unfold short_unit,leanT. cbv zeta. rewrite quick_eq,drop_ok.
 destruct (head_drop (GsT ka i n G) (S m) 0%N) as [-> ->]. reflexivity.
Qed.
Definition long_unit ka i n m G :=
 (Z.to_N ((14-quick ka (i+2) (m+3))/3),
   map (send ka i) (seq (m+3) (n-S m)) ++ [G]).
Lemma long_ok ka i n m G : long_unit ka i n m G=objT ka i n m G.
Proof.
 unfold long_unit,objT,send. rewrite quick_eq. f_equal. f_equal. apply map_ext.
 intro j. now rewrite quick_eq.
Qed.
Fixpoint schedule ka i n G os (ms:list (nat*option nat)) :=
 match ms with
 | [] => os
 | (m,b)::rest =>
   let o:=match b with
    | None => OFull (long_unit ka i n m G)
    | Some k => short_unit ka i n m k G end in
   schedule ka (i+2) (m+1) (L6K ka) (o::os) rest
 end.
Lemma schedule_ok ka ms : forall i n G os,
 schedule ka i n G os ms=trlO ka i n G os ms.
Proof.
 induction ms as [|[m [k|]] ms IH]; intros; cbn [schedule trlO]; [reflexivity| |].
 - rewrite short_ok. apply IH.
 - rewrite long_ok. apply IH.
Qed.
End lin3e332_schedule.

Module lin3perf_tok.
(* The tokens lin3e332_fast.quick ka i j have about 4 p bits.  Here: an interval of width 2 at scale 2^E, E = 4 p + 9 - 96,
   and the residue mod 12 (the same for all tokens), without ever building the token. *)
Import lin3e83_law lin3e332_fast.
Local Open Scope Z_scope.
Lemma shl_lo x k E : 0 <= x -> 0 <= E -> 0 <= E + k -> Z.shiftl x k * 2 ^ E <= x * 2 ^ (E + k).
Proof.
  intros Hx HE Hk. destruct (Z.le_gt_cases 0 k) as [K|K].
  - rewrite Z.shiftl_mul_pow2, Z.pow_add_r by lia. apply Z.eq_le_incl. ring.
  - rewrite Z.shiftl_div_pow2 by lia. assert (EE : 2 ^ E = 2 ^ (E + k) * 2 ^ - k) by (rewrite <- Z.pow_add_r by lia; f_equal; lia). rewrite EE. clear EE.
    pose proof (Z.mul_div_le x (2 ^ - k) ltac:(apply Z.pow_pos_nonneg; lia)) as H.
    pose proof (Z.pow_nonneg 2 (E + k) ltac:(lia)) as N. generalize dependent (2 ^ (E + k)). generalize dependent (2 ^ - k). intros a H b N.
    replace (x / a * (b * a)) with (a * (x / a) * b) by ring. apply Z.mul_le_mono_nonneg_r; [exact N|exact H].
Qed.
Lemma shl_hi x k E : 0 <= x -> 0 <= E -> 0 <= E + k -> x * 2 ^ (E + k) <= (Z.shiftl x k + 1) * 2 ^ E.
Proof.
  intros Hx HE Hk. destruct (Z.le_gt_cases 0 k) as [K|K].
  - rewrite Z.shiftl_mul_pow2, Z.pow_add_r by lia. pose proof (Z.pow_nonneg 2 E ltac:(lia)). lia.
  - rewrite Z.shiftl_div_pow2 by lia. replace (2 ^ E) with (2 ^ (E + k) * 2 ^ - k) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    pose proof (Z.mul_succ_div_gt x (2 ^ - k) ltac:(apply Z.pow_pos_nonneg; lia)) as H.
    pose proof (Z.pow_nonneg 2 (E + k) ltac:(lia)) as N. generalize dependent (2 ^ (E + k)). generalize dependent (2 ^ - k). intros a H b N.
    replace ((x / a + 1) * (b * a)) with (a * Z.succ (x / a) * b) by (unfold Z.succ; ring). apply Z.mul_le_mono_nonneg_r; [exact N|lia].
Qed.
(* rounded powers: lo * 2^(10 u) <= 1021^u * 2^128 <= hi * 2^(10 u) *)
Fixpoint lad (n : nat) (lo hi : Z) : list (Z * Z) :=
  match n with O => [] | S k => (lo, hi) :: lad k (Z.shiftr (1021 * lo) 10) (Z.shiftr (1021 * hi) 10 + 1) end.
Lemma lad_ok n : forall u0 lo hi, 0 <= u0 -> 0 <= lo -> lo * 2 ^ (10 * u0) <= 1021 ^ u0 * 2 ^ 128 <= hi * 2 ^ (10 * u0) ->
  forall j a b, nth_error (lad n lo hi) j = Some (a, b) ->
  0 <= a /\ a * 2 ^ (10 * (u0 + Z.of_nat j)) <= 1021 ^ (u0 + Z.of_nat j) * 2 ^ 128 <= b * 2 ^ (10 * (u0 + Z.of_nat j)).
Proof.
  induction n as [|n IH]; intros u0 lo hi H0 HL H j a b E; [destruct j; discriminate|].
  destruct j as [|j]; cbn [lad nth_error] in E.
  - injection E as <- <-. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. split; [exact HL|exact H].
  - replace (u0 + Z.of_nat (S j)) with ((u0 + 1) + Z.of_nat j) by lia. refine (IH (u0 + 1) _ _ _ _ _ j a b E); [lia| |].
    + apply Z.shiftr_nonneg. lia.
    + rewrite !Z.shiftr_div_pow2 by lia. replace (10 * (u0 + 1)) with (10 * u0 + 10) by ring. rewrite !Z.pow_add_r by lia.
      change (1021 ^ 1) with 1021. change (2 ^ 10) with 1024. pose proof (Z.pow_pos_nonneg 2 (10 * u0) ltac:(lia) ltac:(lia)) as P.
      set (T := 2 ^ (10 * u0)) in *. set (Y := 1021 ^ u0 * 2 ^ 128) in *.
      replace (1021 ^ u0 * 1021 * 2 ^ 128) with (1021 * Y) by (unfold Y; ring). clearbody T Y.
      pose proof (Z.mul_div_le (1021 * lo) 1024 ltac:(lia)) as A. pose proof (Z.mul_succ_div_gt (1021 * hi) 1024 ltac:(lia)) as B.
      split.
      * replace (1021 * lo / 1024 * (T * 1024)) with (1024 * (1021 * lo / 1024) * T) by ring.
        apply Z.le_trans with (1021 * lo * T); [apply Z.mul_le_mono_nonneg_r; lia|]. lia.
      * replace ((1021 * hi / 1024 + 1) * (T * 1024)) with (1024 * Z.succ (1021 * hi / 1024) * T) by (unfold Z.succ; ring).
        apply Z.le_trans with (1021 * hi * T); [(clear - H;lia)|apply Z.mul_le_mono_nonneg_r; (clear - B P;lia)].
Qed.
Definition ladT (n : nat) := lad n (2 ^ 128) (2 ^ 128).
Lemma ladT_ok n j a b : nth_error (ladT n) j = Some (a, b) ->
  0 <= a /\ a * 2 ^ (10 * Z.of_nat j) <= 1021 ^ Z.of_nat j * 2 ^ 128 <= b * 2 ^ (10 * Z.of_nat j).
Proof.
  intro E. refine (lad_ok n 0 _ _ _ _ _ j a b E); [lia|apply Z.pow_nonneg; lia|]. change (10 * 0) with 0. rewrite Z.mul_1_r, Z.mul_1_l. lia.
Qed.
Lemma assoc4 (a b c d : Z) : a * b * (c * d) = a * (b * c) * d. Proof. ring. Qed.
Definition EB (p : Z) : Z := 4 * p - 87.
(* the residue *)
Lemma pow2_60 q : 0 <= q -> 2 ^ (4 * q + 2) mod 60 = 4.
Proof.
  intro H. rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 4) with 16. change (2 ^ 2) with 4. revert q H. apply natlike_ind; [reflexivity|].
  intros q H IH. rewrite Z.pow_succ_r by lia. replace (16 * 16 ^ q * 4) with (16 * (16 ^ q * 4)) by ring.
  rewrite <- Z.mul_mod_idemp_r, IH by lia. reflexivity.
Qed.
Lemma pow1021_60 u : 0 <= u -> 1021 ^ u mod 60 = 1.
Proof.
  revert u. apply natlike_ind; [reflexivity|]. intros u H IH. rewrite Z.pow_succ_r by lia. rewrite <- Z.mul_mod_idemp_r, IH by lia. reflexivity.
Qed.
Lemma small_ones Q S y KK : 2 ^ 200 <= Q -> S * 2 ^ 96 = 2 * (Q * (Q * (Q * Q))) -> 0 <= y -> 0 <= KK <= 2 ^ 100 -> 30 * (y * (Q * (Q * Q))) <= 2 ^ 180 * S ->
  6 * (y * (Q * Q)) <= S /\ 6 * Q + y * Q + (KK + y) / 5 <= S /\ 0 <= (KK + y) / 5.
Proof.
  intros HQ HS Hy HK HY. assert (Q0 : 0 < Q) by lia.
  assert (Q2 : 0 < Q * Q) by (apply Z.mul_pos_pos; lia). assert (Q3 : 0 < Q * (Q * Q)) by (apply Z.mul_pos_pos; lia).
  assert (A1 : 2 ^ 100 * (Q * (Q * Q)) <= S).
  { assert (2 ^ 200 * (Q * (Q * Q)) <= Q * (Q * (Q * Q))) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (A2 : y <= 2 ^ 85 * Q).
  { apply (Z.mul_le_mono_pos_r _ _ _ Q3). replace (2 ^ 85 * Q * (Q * (Q * Q))) with (2 ^ 85 * (Q * (Q * (Q * Q)))) by ring. lia. }
  assert (A3 : y * (Q * Q) <= 2 ^ 85 * (Q * (Q * Q))).
  { replace (2 ^ 85 * (Q * (Q * Q))) with (2 ^ 85 * Q * (Q * Q)) by ring. apply Z.mul_le_mono_nonneg_r; lia. }
  assert (A4 : 1 * Q <= Q * Q) by (apply Z.mul_le_mono_nonneg_r; lia). assert (A5 : 1 * (Q * Q) <= Q * (Q * Q)) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (A6 : y * Q <= 2 ^ 85 * (Q * Q)).
  { replace (2 ^ 85 * (Q * Q)) with (2 ^ 85 * Q * Q) by ring. apply Z.mul_le_mono_nonneg_r; lia. }
  repeat split; [lia|lia|apply Z.div_pos; [clear - Hy HK; lia|reflexivity]].
Qed.
Lemma pows p : 200 <= p -> let Q := 2 ^ (p + 2) in
  2 ^ (4 * p + 9) = 2 ^ 96 * 2 ^ (4 * p - 87) /\ 2 ^ (p + 3) = 2 * Q /\ 2 ^ (3 * p + 7) = 2 * (Q * (Q * Q)) /\
  2 ^ (2 * p + 5) = 2 * (Q * Q) /\ 2 ^ (4 * p - 87) * 2 ^ 96 = 2 * (Q * (Q * (Q * Q))).
Proof.
  intros H Q. assert (H2 : 0 <= p + 2) by lia. assert (H1 : 0 <= 1) by lia.
  assert (E1 : 2 ^ (4 * p + 9) = 2 ^ 96 * 2 ^ (4 * p - 87)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (D2 : 2 ^ (p + 2 + (p + 2)) = Q * Q) by (apply Z.pow_add_r; exact H2). assert (N2 : 0 <= p + 2 + (p + 2)) by lia.
  repeat split.
  - exact E1.
  - replace (p + 3) with (1 + (p + 2)) by ring. rewrite Z.pow_add_r by assumption. reflexivity.
  - replace (3 * p + 7) with (1 + ((p + 2) + ((p + 2) + (p + 2)))) by ring. rewrite Z.pow_add_r, (Z.pow_add_r 2 (p + 2)), D2 by (clear - H N2;lia). reflexivity.
  - replace (2 * p + 5) with (1 + ((p + 2) + (p + 2))) by ring. rewrite Z.pow_add_r, D2 by lia. reflexivity.
  - rewrite Z.mul_comm, <- E1. replace (4 * p + 9) with (1 + ((p + 2) + ((p + 2) + ((p + 2) + (p + 2))))) by ring.
    rewrite Z.pow_add_r, (Z.pow_add_r 2 (p + 2)), (Z.pow_add_r 2 (p + 2)), D2 by (clear - H N2;lia). reflexivity.
Qed.
Section Tok.
Variable ka : nat.
Let p := pK ka.
Let A := 1479 * cqK ka.
Let KK := 320 * uK ka + 103.
Hypothesis Hp : 200 <= p.
Hypothesis HK : 0 <= KK <= 2 ^ 100.
Hypothesis HA : 0 <= A.

Definition ev (n : Z) : Z := if Z.even n then 4 else 8.
Definition tmod : Z :=
  (ev (4 * p + 9) + 3 * ev (p + 3) - (15 * ev (3 * p + 7) + 3 * ev (2 * p + 5) - ev (p + 2)) * (4 * A) + (KK + 4 * A) mod 60 / 5) mod 12.
Lemma ev_ok n : 2 <= n -> 2 ^ n mod 12 = ev n.
Proof.
  intro H. unfold ev. rewrite (Z.div2_odd n) at 1. rewrite <- Z.negb_odd. rewrite Z.div2_div. pose proof (Z.div_mod n 2 ltac:(lia)) as D.
  assert (P : forall q, 0 <= q -> 2 ^ (2 * (q + 1)) mod 12 = 4).
  { apply natlike_ind; [reflexivity|]. intros q Hq IH. replace (2 * (Z.succ q + 1)) with (2 + 2 * (q + 1)) by lia. rewrite Z.pow_add_r by lia.
    rewrite <- Z.mul_mod_idemp_r, IH by lia. reflexivity. }
  specialize (P (n / 2 - 1) ltac:(lia)). replace (n / 2 - 1 + 1) with (n / 2) in P by lia.
  destruct (Z.odd n); cbn [Z.b2z negb].
  - rewrite Z.pow_add_r by lia. rewrite <- Z.mul_mod_idemp_l, P by lia. reflexivity.
  - rewrite Z.add_0_r. exact P.
Qed.
Lemma ev_ex n : 2 <= n -> exists q, 2 ^ n = 12 * q + ev n.
Proof. intro H. exists (2 ^ n / 12). rewrite <- (ev_ok n H). apply Z.div_mod. lia. Qed.
Lemma y_mod u s : 0 <= u -> (exists q, 0 <= q /\ s = 4 * q + 2) -> exists k, A * 1021 ^ u * 2 ^ s = 60 * k + 4 * A.
Proof.
  intros Hu (q & Hq & ->). pose proof (Z.div_mod (2 ^ (4 * q + 2)) 60 ltac:(lia)) as D. rewrite (pow2_60 q Hq) in D.
  pose proof (Z.div_mod (1021 ^ u) 60 ltac:(lia)) as B. rewrite (pow1021_60 u Hu) in B.
  set (a := 2 ^ (4 * q + 2) / 60) in *. set (b := 1021 ^ u / 60) in *. rewrite D, B. exists (A * (60 * b * a + 4 * b + a)). ring.
Qed.
Lemma tmod_ok y : (exists k, y = 60 * k + 4 * A) ->
  (2 ^ (4 * p + 9) + 3 * 2 ^ (p + 3) - (15 * y * 2 ^ (3 * p + 7) + 3 * y * 2 ^ (2 * p + 5) - y * 2 ^ (p + 2)) + (KK + y) / 5) mod 12 = tmod.
Proof.
  intros (k & ->). unfold tmod.
  destruct (ev_ex (4 * p + 9) ltac:(lia)) as (q1 & ->). destruct (ev_ex (p + 3) ltac:(lia)) as (q2 & ->).
  destruct (ev_ex (3 * p + 7) ltac:(lia)) as (q3 & ->). destruct (ev_ex (2 * p + 5) ltac:(lia)) as (q4 & ->). destruct (ev_ex (p + 2) ltac:(lia)) as (q5 & ->).
  generalize (ev (4 * p + 9)) (ev (p + 3)) (ev (3 * p + 7)) (ev (2 * p + 5)) (ev (p + 2)). intros e1 e2 e3 e4 e5.
  assert (E : (KK + (60 * k + 4 * A)) / 5 = 12 * (k + (KK + 4 * A) / 60) + (KK + 4 * A) mod 60 / 5).
  { pose proof (Z.div_mod (KK + 4 * A) 60 ltac:(lia)). pose proof (Z.mod_pos_bound (KK + 4 * A) 60 ltac:(lia)). lia. }
  rewrite E. generalize ((KK + 4 * A) mod 60 / 5) (k + (KK + 4 * A) / 60). intros f h. set (B := 4 * A).
  match goal with |- ?l mod 12 = ?r mod 12 => replace l with (r + (q1 + 3 * q2 - (15 * (60 * k + B) * q3 + 75 * k * e3 + 3 * (60 * k + B) * q4 + 15 * k * e4 - (60 * k + B) * q5 - 5 * k * e5) + h) * 12) by ring end.
  apply Z.mod_add. lia.
Qed.
(* the interval *)
Definition tokI (lt : list (Z * Z)) (i j : nat) : option (Z * Z) :=
  let u := Z.of_nat (j - 2) in
  match nth_error lt (j - 2) with
  | None => None
  | Some (lo, hi) =>
      let k := 4 * Z.of_nat i + 2 * u - 40 - p in
      let yh := Z.shiftl (15 * A * hi) k + 1 in
      if (8 * u + 8 <=? 4 * Z.of_nat i) && (yh <=? 2 ^ 180) then Some (2 ^ 96 - yh - 1, 2 ^ 96 - Z.shiftl (15 * A * lo) k + 1) else None
  end.
Definition Rt (t : Z) (x : option (Z * Z)) : Prop :=
  match x with None => True | Some (a, b) => a * 2 ^ EB p <= t <= b * 2 ^ EB p /\ t mod 12 = tmod end.
Lemma tokI_ok n i j : Rt (quick ka i j) (tokI (ladT n) i j).
Proof.
  unfold tokI. cbv zeta. destruct (nth_error (ladT n) (j - 2)) as [[lo hi]|] eqn:E; [|exact I].
  apply ladT_ok in E. destruct E as (L0 & L1 & L2). set (u := Z.of_nat (j - 2)) in *. assert (Hu : 0 <= u) by (unfold u; lia).
  match goal with |- Rt _ (if ?b then _ else _) => destruct b eqn:C; [|exact I] end. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1, C2.
  set (I4 := 4 * Z.of_nat i) in *. set (s := I4 - 6 - 8 * u).
  assert (Hs : exists q, 0 <= q /\ s = 4 * q + 2) by (exists (Z.of_nat i - 2 - 2 * u); unfold s, I4 in *; lia).
  set (y := A * 1021 ^ u * 2 ^ s).
  assert (EQ : quick ka i j = 2 ^ (4 * p + 9) + 3 * 2 ^ (p + 3) - (15 * y * 2 ^ (3 * p + 7) + 3 * y * 2 ^ (2 * p + 5) - y * 2 ^ (p + 2)) + (KK + y) / 5).
  { unfold quick. cbv zeta. rewrite !shift_ok, !p2_pow. reflexivity. }
  rewrite EQ. clear EQ. unfold Rt. split; [|apply tmod_ok; apply y_mod; assumption].
  assert (Hy : 0 <= y) by (unfold y; apply Z.mul_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; [exact HA|apply Z.pow_nonneg; (clear;lia)]|apply Z.pow_nonneg; (clear;lia)]).
  set (k := I4 + 2 * u - 40 - p) in *. set (E0 := EB p) in *.
  assert (HE : E0 = 4 * p - 87) by reflexivity.
  set (Y := 15 * y * 2 ^ (3 * p + 7)).
  assert (EY : Y * 2 ^ 128 = 15 * A * (1021 ^ u * 2 ^ 128) * 2 ^ (s + (3 * p + 7))).
  { unfold Y, y. rewrite (Z.pow_add_r 2 s (3 * p + 7)) by (first [clear - C1 Hp I4 p s u; lia | clear - Hp p; lia | lia]). generalize (2 ^ (3 * p + 7)) (2 ^ s) (1021 ^ u) (2 ^ 128). intros. ring. }
  assert (EK : 10 * u + (s + (3 * p + 7)) = 128 + E0 + k) by (unfold k, s; rewrite HE; ring).
  assert (PP : 0 <= 2 ^ (s + (3 * p + 7))) by (apply Z.pow_nonneg; lia).
  assert (PW : 0 < 2 ^ 128) by lia.
  assert (Bh : Y <= (Z.shiftl (15 * A * hi) k + 1) * 2 ^ E0).
  { apply (Z.mul_le_mono_pos_r _ _ (2 ^ 128) PW). rewrite EY.
    apply Z.le_trans with (15 * A * hi * 2 ^ (128 + E0 + k)).
    - rewrite <- EK, (Z.pow_add_r 2 (10 * u)) by (clear - C1 Hp I4 p s u; lia).
      rewrite (assoc4 (15 * A) hi).
      apply Z.mul_le_mono_nonneg_r; [exact PP|]. apply Z.mul_le_mono_nonneg_l; [(clear - A C1 EY HA Hp Hu Hy I4 PW Y p s u y; lia)|exact L2].
    - assert (H0 : 0 <= hi) by (destruct (Z.le_gt_cases 0 hi) as [G|G]; [exact G|]; exfalso;
        assert (0 <= 1021 ^ u * 2 ^ 128) by (apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg; (clear;lia)|(clear;lia)]);
        pose proof (Z.mul_neg_pos hi (2 ^ (10 * u)) ltac:(clear - G;lia) ltac:(apply Z.pow_pos_nonneg; (first [clear - C1 G Hp Hu I4 L2 PW p s u; lia | clear; lia | lia]))); (clear - C1 G H0 Hp Hu I4 L2 PW p s u; lia)).
      rewrite <- (Z.mul_assoc _ (2 ^ E0) (2 ^ 128)), <- (Z.pow_add_r 2 E0 128) by (first [clear - C1 E0 HE Hp I4 p s u; lia | clear; lia | lia]). replace (128 + E0 + k) with (E0 + 128 + k) by ring.
      apply shl_hi; [apply Z.mul_nonneg_nonneg; (first [clear - A C1 EY H0 HA Hp Hu Hy I4 PW Y p s u y; lia | clear - A C1 EY HA Hp Hu Hy I4 PW Y p s u y; lia | clear - H0; lia | lia])|(clear - C1 E0 HE Hp I4 p s u; lia)|(clear - C1 E0 HE Hp I4 k p s u; lia)]. }
  assert (Bl : Z.shiftl (15 * A * lo) k * 2 ^ E0 <= Y).
  { apply (Z.mul_le_mono_pos_r _ _ (2 ^ 128) PW). rewrite EY.
    apply Z.le_trans with (15 * A * lo * 2 ^ (128 + E0 + k)).
    - rewrite <- (Z.mul_assoc _ (2 ^ E0) (2 ^ 128)), <- (Z.pow_add_r 2 E0 128) by (first [clear - C1 E0 HE Hp I4 p s u; lia | clear; lia | lia]). replace (128 + E0 + k) with (E0 + 128 + k) by ring.
      apply shl_lo; [apply Z.mul_nonneg_nonneg; (first [clear - A C1 E0 EY HA HE Hp Hu Hy I4 L0 PW Y p s u y; lia | clear - A C1 E0 EY HA HE Hp Hu Hy I4 PW Y p s u y; lia | clear - L0; lia | lia])|(clear - C1 E0 HE Hp I4 p s u; lia)|(clear - C1 E0 HE Hp I4 k p s u; lia)].
    - rewrite <- EK, (Z.pow_add_r 2 (10 * u)) by (first [clear - C1 E0 HE Hp I4 p s u; lia | clear - C1 Hp I4 p s u; lia | lia]).
      rewrite (assoc4 (15 * A) lo).
      apply Z.mul_le_mono_nonneg_r; [exact PP|]. apply Z.mul_le_mono_nonneg_l; [(clear - A C1 E0 EY HA HE Hp Hu Hy I4 PW Y p s u y; lia)|exact L1]. }
  set (yh := Z.shiftl (15 * A * hi) k + 1) in *. set (yl := Z.shiftl (15 * A * lo) k) in *. clearbody yh yl.
  set (S := 2 ^ E0) in *. set (Q := 2 ^ (p + 2)).
  assert (HQ : 2 ^ 200 <= Q) by (unfold Q; apply Z.pow_le_mono_r; (first [clear - Hp p; lia | clear; lia | lia])).
  destruct (pows p ltac:((clear - Hp p; lia))) as (E1 & E2 & E3 & E4 & E5). change (2 ^ (4 * p - 87)) with S in E1, E5. fold Q in E2, E3, E4, E5.
  assert (S0 : 0 <= S) by (unfold S; apply Z.pow_nonneg; (clear; lia)).
  assert (Y30 : Y = 30 * (y * (Q * (Q * Q)))) by (unfold Y; rewrite E3; ring).
  destruct (small_ones Q S y KK HQ E5 Hy HK) as (T1 & T2 & T3).
  { rewrite <- Y30. apply Z.le_trans with (yh * S); [exact Bh|apply Z.mul_le_mono_nonneg_r; assumption]. }
  assert (T0 : 0 <= y * Q) by (apply Z.mul_nonneg_nonneg; (first [clear - HQ Hy KK PW Q y; lia | clear - Hy KK PW y; lia | clear - HQ KK PW Q y; lia | lia])).
  fold Y. rewrite E1, E2, E4. replace (3 * y * (2 * (Q * Q))) with (6 * (y * (Q * Q))) by ring.
  clear - Bh Bl T0 T1 T2 T3 HQ. clearbody Y S Q. split; lia.
Qed.
End Tok.
End lin3perf_tok.

Module lin3perf_tab.
(* The class test kobsb over pack over schedule, run on descriptions of the numbers:
   A6 k: the number 6 * LpF k;  AI r lo hi: residue r mod 4 and lo * 2^E <= v <= hi * 2^E;  AT: nothing known. *)
Import lin3e35_kap lin3e37_lean lin3e83_law lin3e108_l1s lin3e51_vseg lin3e123_chk lin3e331_unit lin3e331_pack lin3e332_fast lin3e332_schedule
 lin3perf_tok.
Local Open Scope Z_scope.
Inductive av := A6 (k : nat) | AI (r lo hi : Z) | AT.
Inductive asg := ASG (a : av) | ASD (q m : nat).
Inductive aob := AFull (g : av) (gs : list av) | ALean (K jj : nat) (t2 g : av) (gs : list av).
Section Tab.
Variable ka : nat.
Hypothesis Hp : 200 <= pK ka.
Hypothesis HK : 0 <= 320 * uK ka + 103 <= 2 ^ 100.
Hypothesis HA : 0 <= 1479 * cqK ka.
Variable nl : nat.
Let E := EB (pK ka).
Definition Rv (v : N) (a : av) : Prop :=
  match a with
  | A6 k => v = (6 * lin3e0_fastphi.LpF k)%N
  | AI r lo hi => Z.of_N v mod 4 = r /\ lo * 2 ^ E <= Z.of_N v <= hi * 2 ^ E
  | AT => True
  end.
Lemma S_big : 2 ^ 100 <= 2 ^ E.
Proof. apply Z.pow_le_mono_r; unfold E, EB; lia. Qed.
(* one token t: t - 2, (14 - t) / 3 and g - 4 (t - 14) / 3 - 12 *)
Variable tm : Z.
Hypothesis Htm : tm = tmod ka.
Definition aemit (x : option (Z * Z)) : av :=
  match x with Some (lo, hi) => if 2 <=? lo then AI ((tm + 10) mod 4) (lo - 1) hi else AT | None => AT end.
Definition along (x : option (Z * Z)) : av :=
  match x with Some (lo, hi) => if hi <=? -1 then AI ((14 - tm) mod 12 / 3) (- hi / 3) (- lo / 3 + 2) else AT | None => AT end.
Definition ashort (h : av) (x : option (Z * Z)) : av :=
  match h, x with
  | AI r a b, Some (lo, hi) =>
      let l := a - 4 * hi / 3 - 2 in if 0 <=? l then AI r l (b - 4 * lo / 3 + 1) else AT
  | _, _ => AT
  end.
Lemma aemit_ok t x : Rt ka t x -> Rv (Z.to_N (t - 2)) (aemit x).
Proof.
  destruct x as [[lo hi]|]; [|intros _; exact I]. cbn [Rt aemit]. rewrite <- Htm. intros [[H1 H2] H3].
  destruct (2 <=? lo) eqn:C; [|exact I]. apply Z.leb_le in C. pose proof S_big as SB. fold E in H1, H2. cbn [Rv].
  set (S := 2 ^ E) in *. clearbody S. assert (2 * S <= lo * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z2N.id by lia. clear - H1 H2 H3 SB. split; [|lia]. pose proof (Z.div_mod t 12 ltac:(lia)). lia.
Qed.
Lemma along_ok t x : Rt ka t x -> Rv (Z.to_N ((14 - t) / 3)) (along x).
Proof.
  destruct x as [[lo hi]|]; [|intros _; exact I]. cbn [Rt along]. rewrite <- Htm. intros [[H1 H2] H3].
  destruct (hi <=? -1) eqn:C; [|exact I]. apply Z.leb_le in C. pose proof S_big as SB. fold E in H1, H2. cbn [Rv].
  set (S := 2 ^ E) in *. clearbody S. assert (hi * S <= -1 * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (3 * (- hi / 3) * S <= - hi * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (- lo * S <= (3 * (- lo / 3) + 2) * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (0 <= (14 - t) / 3) by (apply Z.div_pos; lia).
  rewrite Z2N.id by assumption. split.
  - clear - H3. pose proof (Z.div_mod t 12 ltac:(lia)). lia.
  - generalize dependent (- hi / 3). generalize dependent (- lo / 3). intros a Ha b Hb. clear - H1 H2 Ha Hb SB. split; lia.
Qed.
Lemma ashort_ok h a t x : Rv h a -> Rt ka t x -> Rv (Z.to_N (Z.of_N h - 4 * ((t - 14) / 3) - 12)) (ashort a x).
Proof.
  destruct a as [k|r la ha|]; [intros _ _; exact I| |intros _ _; exact I]. destruct x as [[lo hi]|]; [|intros _ _; exact I].
  cbn [Rt ashort Rv]. rewrite <- Htm. intros [G1 [G2 G3]] [[H1 H2] H3]. cbv zeta.
  destruct (0 <=? la - 4 * hi / 3 - 2) eqn:C; [|exact I]. apply Z.leb_le in C. pose proof S_big as SB. fold E in H1, H2. cbn [Rv].
  set (S := 2 ^ E) in *. clearbody S.
  assert (A1 : 4 * hi * S <= (3 * (4 * hi / 3) + 2) * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (A2 : 3 * (4 * lo / 3) * S <= 4 * lo * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (A3 : 0 * S <= (la - 4 * hi / 3 - 2) * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  generalize dependent (4 * hi / 3). generalize dependent (4 * lo / 3). intros a A2 b C A1 A3.
  assert (Q : 3 * ((t - 14) / 3) <= t - 14 <= 3 * ((t - 14) / 3) + 2) by lia. generalize dependent ((t - 14) / 3). intros q Q.
  assert (B1 : (la - b - 2) * S <= Z.of_N h - 4 * q - 12) by (clear - G2 H2 A1 Q SB; lia).
  assert (B2 : Z.of_N h - 4 * q - 12 <= (ha - a + 1) * S) by (clear - G3 H1 A2 Q SB; lia).
  rewrite Z2N.id by lia. split; [|split; assumption]. clear - G1. lia.
Qed.
(* the tests *)
Definition agap (a : av) (rho : nat) (blo bhi : Z) : bool :=
  match a with
  | AI r lo hi => (r =? Z.of_nat rho) && (E <=? blo) && (E <=? bhi) && (Z.shiftl 1 (blo - E) <=? lo) && (hi <? Z.shiftl 1 (bhi - E))
  | _ => false
  end.
Lemma agap_ok v a rho blo bhi : Rv v a -> agap a rho blo bhi = true -> gapb v rho blo bhi = true.
Proof.
  destruct a as [k|r lo hi|]; [discriminate| |discriminate]. cbn [Rv agap]. intros [H1 [H2 H3]] H. bz. apply Z.eqb_eq in H. apply Z.ltb_lt in H0.
  rewrite Z.shiftl_1_l in *. pose proof S_big as SB. assert (E0 : 0 <= E) by (unfold E, EB; lia).
  assert (P1 : 2 ^ blo <= Z.of_N v).
  { replace blo with ((blo - E) + E) by ring. rewrite Z.pow_add_r by lia. apply Z.le_trans with (lo * 2 ^ E); [apply Z.mul_le_mono_nonneg_r; lia|exact H2]. }
  assert (P2 : Z.of_N v < 2 ^ bhi).
  { replace bhi with ((bhi - E) + E) by ring. rewrite Z.pow_add_r by lia. apply Z.le_lt_trans with (hi * 2 ^ E); [exact H3|apply Z.mul_lt_mono_pos_r; lia]. }
  assert (P0 : 0 < 2 ^ blo) by (apply Z.pow_pos_nonneg; lia).
  assert (V : (0 < v)%N) by lia.
  unfold gapb. apply andb_true_iff; split; [apply andb_true_iff; split; [apply andb_true_iff; split; [apply andb_true_iff; split|]|]|].
  - apply Nat.eqb_eq. lia.
  - apply N.ltb_lt. exact V.
  - apply Z.leb_le. lia.
  - apply Z.leb_le. replace blo with (Z.of_N (Z.to_N blo)) by lia. apply N2Z.inj_le. apply N.log2_le_pow2; [exact V|].
    apply N2Z.inj_le. rewrite N2Z.inj_pow. replace (Z.of_N (Z.to_N blo)) with blo by lia. exact P1.
  - apply Z.leb_le. rewrite N.size_log2 by lia. replace bhi with (Z.of_N (Z.to_N bhi)) by lia. apply N2Z.inj_le. apply N.le_succ_l.
    apply N.log2_lt_pow2; [exact V|]. apply N2Z.inj_lt. rewrite N2Z.inj_pow. replace (Z.of_N (Z.to_N bhi)) with bhi by lia. exact P2.
Qed.
Definition Rs (s : seg) (a : asg) : Prop :=
  match s, a with SG h, ASG x => Rv h x | SD q m, ASD q' m' => q = q' /\ m = m' | _, _ => False end.
Definition a6is (a : av) (n : N) : bool := match a with A6 k => (N.of_nat k =? n)%N | _ => false end.
Fixpoint asegs (fuel : nat) (ss0 : list asg) (ss : list sgb) : bool :=
  match fuel with
  | O => false
  | S f =>
    match ss with
    | [] => match ss0 with [] => true | _ => false end
    | GBm rho blo bhi :: r => match ss0 with ASG h :: t => agap h rho blo bhi && asegs f t r | _ => false end
    | DBt q0 n :: r =>
        if (n =? 0)%N then asegs f ss0 r else
        match ss0 with
        | ASG h :: t => a6is h (q0 + n - 1) && asegs f t (DBt q0 (n - 1) :: r)
        | ASD a m :: t => (N.of_nat m <=? n)%N && (N.of_nat a =? q0 + (n - N.of_nat m))%N && asegs f t (DBt q0 (n - N.of_nat m) :: r)
        | [] => false
        end
    end
  end.
Lemma asegs_ok f : forall ss0 as0 ss, Forall2 Rs ss0 as0 -> asegs f as0 ss = true -> segsS f ss0 ss = true.
Proof.
  induction f as [|f IH]; intros ss0 as0 ss R H; [discriminate|]. cbn [asegs segsS] in *.
  destruct ss as [|[rho blo bhi|q0 n] r].
  - inversion R; subst; [reflexivity|discriminate].
  - inversion R as [|s a ss1 as1 Rh Rr]; subst; [discriminate|]. destruct a as [x|q' m']; [|discriminate]. destruct s as [h|q m]; [|destruct Rh].
    apply andb_prop in H as [H1 H2]. rewrite (agap_ok _ _ _ _ _ Rh H1), (IH _ _ _ Rr H2). reflexivity.
  - destruct (n =? 0)%N; [exact (IH _ _ _ R H)|].
    inversion R as [|s a ss1 as1 Rh Rr]; subst; [discriminate|]. destruct a as [x|q' m']; destruct s as [h|q m]; try destruct Rh.
    + apply andb_prop in H as [H1 H2]. rewrite (IH _ _ _ Rr H2). destruct x as [k|? ? ?|]; try discriminate. apply N.eqb_eq in H1.
      cbn [Rs Rv] in Rh. rewrite Rh, <- H1, Nat2N.id, N.eqb_refl. reflexivity.
    + subst. apply andb_prop in H as [H1 H2]. rewrite H1, (IH _ _ _ Rr H2). reflexivity.
Qed.
Definition akob := (list asg * av)%type.
Definition Rk (o : kob) (a : akob) : Prop := match o with KA ss0 g => Forall2 Rs ss0 (fst a) /\ Rv g (snd a) | KB _ _ => False end.
Definition akobb (o : akob) (x : itb) : bool :=
  match x with
  | JOc (OAb ss rho blo bhi) => asegs (2 * length (fst o) + 2 * length ss + 4) (fst o) ss && agap (snd o) rho blo bhi
  | _ => false
  end.
Fixpoint akobsb (os : list akob) (xs : list itb) : bool :=
  match os, xs with [], [] => true | o :: os', x :: xs' => akobb o x && akobsb os' xs' | _, _ => false end.
Lemma F2_len {X Y} (R : X -> Y -> Prop) l l' : Forall2 R l l' -> length l = length l'.
Proof. induction 1; cbn; congruence. Qed.
Lemma akobsb_ok os aos : Forall2 Rk os aos -> forall xs, akobsb aos xs = true -> kobsb os xs = true.
Proof.
  induction 1 as [|o a os aos Rh Rr IH]; intros [|x xs] H; try discriminate; [reflexivity|]. cbn [akobsb kobsb] in *.
  apply andb_prop in H as [H1 H2]. rewrite (IH _ H2), andb_true_r. destruct o as [ss0 g|? ?]; [|destruct Rh]. destruct Rh as [R1 R2]. destruct a as [as0 b].
  destruct x as [[ss rho blo bhi| |]|]; try discriminate. cbn [akobb kobb fst snd] in *. apply andb_prop in H1 as [H3 H4].
  rewrite (F2_len _ _ _ R1), (asegs_ok _ _ _ _ R1 H3), (agap_ok _ _ _ _ _ R2 H4). reflexivity.
Qed.
(* pack *)
Definition apackA gs p g : akob := (map ASG gs ++ [ASD 1 (p - 1); ASD 0 1], g).
Definition alean (k j : nat) (t2 : av) : list av := map (fun i => A6 (k + i)) (rev (seq 1 j)) ++ [t2; A6 k].
Lemma F2_segs gs ags : Forall2 Rv gs ags -> Forall2 Rs (map SG gs) (map ASG ags).
Proof. induction 1; cbn [map]; constructor; assumption. Qed.
Lemma apackA_ok gs ags p g a : Forall2 Rv gs ags -> Rv g a -> Rk (packA gs p g) (apackA ags p a).
Proof.
  intros H1 H2. split; [|exact H2]. cbn [apackA fst]. apply Forall2_app; [apply F2_segs, H1|]. unfold unit_segs. repeat constructor.
Qed.
Lemma alean_ok k j t t2 : Rv (t - 2)%N t2 -> Forall2 Rv (fast_lean k j t) (alean k j t2).
Proof.
  intro H. unfold fast_lean, alean. apply Forall2_app; [|repeat constructor; assumption].
  induction (rev (seq 1 j)) as [|i l IH]; cbn [map]; constructor; [reflexivity|exact IH].
Qed.
Definition Ro (o : obL) (a : aob) : Prop :=
  match o, a with
  | OFull x, AFull g' gs' => Rv (fst x) g' /\ Forall2 Rv (snd x) gs'
  | OLean k j t g gs, ALean k' j' t' g' gs' => k = k' /\ j = j' /\ Rv (t - 2)%N t' /\ Rv g g' /\ Forall2 Rv gs gs'
  | _, _ => False
  end.
Fixpoint apack (pre : list av) (os : list aob) : option (list akob * list av) :=
  match os with
  | [] => Some ([], pre)
  | AFull g gs :: tl => match apack gs tl with Some (ks, post) => Some (apackA pre (PK ka) g :: ks, post) | None => None end
  | ALean O _ _ _ _ :: _ => None
  | ALean (S k) j t g gs :: tl =>
      match apack gs tl with Some (ks, post) => Some (apackA (pre ++ alean (S k) j t) (S k) g :: ks, post) | None => None end
  end.
Lemma apack_ok os aos : Forall2 Ro os aos -> forall pre apre ks' post', Forall2 Rv pre apre -> apack apre aos = Some (ks', post') ->
  exists ks post, pack ka pre os = Some (ks, post) /\ Forall2 Rk ks ks' /\ Forall2 Rv post post'.
Proof.
  induction 1 as [|o a os aos Rh Rr IH]; intros pre apre ks' post' Rp H.
  - injection H as <- <-. exists (@nil kob), pre. split; [reflexivity|]. split; [constructor|exact Rp].
  - destruct o as [[g gs]|k j t g gs], a as [g' gs'|k' j' t' g' gs']; try destruct Rh as []; cbn [Ro fst snd] in *; cbn [apack pack] in *.
    + destruct (apack gs' aos) as [[ks1 p1]|] eqn:EA; [|discriminate]. injection H as <- <-.
      destruct (IH gs gs' ks1 p1 ltac:(assumption) EA) as (ks & post & -> & K1 & K2). do 2 eexists. split; [reflexivity|]. split; [|exact K2].
      constructor; [apply apackA_ok; assumption|exact K1].
    + match goal with X : _ /\ _ /\ _ /\ _ |- _ => destruct X as (-> & R1 & R2 & R3) | X : _ /\ _ /\ _ |- _ => destruct X as (R1 & R2 & R3) end.
      subst. destruct k' as [|k]; [discriminate|].
      destruct (apack gs' aos) as [[ks1 p1]|] eqn:EA; [|discriminate]. injection H as <- <-.
      destruct (IH gs gs' ks1 p1 R3 EA) as (ks & post & -> & K1 & K2). do 2 eexists. split; [reflexivity|]. split; [|exact K2].
      constructor; [apply apackA_ok; [apply Forall2_app; [exact Rp|apply alean_ok; exact R1]|exact R2]|exact K1].
Qed.
(* schedule *)
Definition tk (lt : list (Z * Z)) (i j : nat) : option (Z * Z) := tokI ka lt i j.
Lemma tk_ok i j : Rt ka (quick ka i j) (tk (ladT nl) i j).
Proof. apply tokI_ok; assumption. Qed.
Definition asend lt i j : av := aemit (tk lt i j).
Definition adrop lt (i n : nat) G (k : nat) : list av := map (asend lt i) (seq (2 + k) (n - k)) ++ skipn (k - n) [G].
Definition ahd (l : list av) : av := match l with a :: _ => a | [] => AT end.
Definition aS lt (i n m k : nat) G : aob :=
  let t := tk lt (i + 2) (m + 3) in let rest := adrop lt i n G (S m) in
  ALean k (PK ka - k - 1) (aemit t) (ashort (ahd rest) t) (tl rest).
Definition aL lt (i n m : nat) G : aob := AFull (along (tk lt (i + 2) (m + 3))) (map (asend lt i) (seq (m + 3) (n - S m)) ++ [G]).
Fixpoint asched lt (i n : nat) G os (ms : list (nat * option nat)) : list aob :=
  match ms with
  | [] => os
  | (m, b) :: rest => let o := match b with None => aL lt i n m G | Some k => aS lt i n m k G end in asched lt (i + 2)%nat (m + 1)%nat (A6 (PK ka)) (o :: os) rest
  end.
Lemma asend_ok i l : Forall2 Rv (map (send ka i) l) (map (asend (ladT nl) i) l).
Proof. induction l as [|j l IH]; cbn [map]; constructor; [apply aemit_ok, tk_ok|exact IH]. Qed.
Lemma skipn1 G a k : Rv G a -> Forall2 Rv (skipn k [G]) (skipn k [a]).
Proof. intro H. destruct k as [|[|k]]; cbn; repeat constructor; assumption. Qed.
Lemma aS_ok i n m k G a : Rv G a -> Ro (short_unit ka i n m k G) (aS (ladT nl) i n m k a).
Proof.
  intro H. unfold short_unit, aS. cbv zeta. cbn [Ro]. pose proof (tk_ok (i + 2) (m + 3)) as T.
  assert (D : Forall2 Rv (drop ka i n G (S m)) (adrop (ladT nl) i n a (S m))) by (apply Forall2_app; [apply asend_ok|apply skipn1, H]).
  split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - replace (Z.to_N (quick ka (i + 2) (m + 3)) - 2)%N with (Z.to_N (quick ka (i + 2) (m + 3) - 2)) by lia. apply aemit_ok, T.
  - apply ashort_ok; [|exact T]. inversion D; [exact I|assumption].
  - inversion D; [constructor|assumption].
Qed.
Lemma aL_ok i n m G a : Rv G a -> Ro (OFull (long_unit ka i n m G)) (aL (ladT nl) i n m a).
Proof.
  intro H. split; cbn [long_unit fst snd]; [apply along_ok, tk_ok|]. apply Forall2_app; [apply asend_ok|repeat constructor; exact H].
Qed.
Lemma asched_ok ms : forall i n G a os aos, Rv G a -> Forall2 Ro os aos -> Forall2 Ro (schedule ka i n G os ms) (asched (ladT nl) i n a aos ms).
Proof.
  induction ms as [|[m [k|]] ms IH]; intros i n G a os aos H R; cbn [schedule asched]; [exact R| |].
  - apply IH; [reflexivity|]. constructor; [apply aS_ok; exact H|exact R].
  - apply IH; [reflexivity|]. constructor; [apply aL_ok; exact H|exact R].
Qed.
(* the whole table; both tables end with one more unit *)
Definition atable lt (apre : list av) (i n : nat) (ms : list (nat * option nat)) (ag : av) (xs : list itb) : bool :=
  match apack apre (asched lt i n (A6 (PK ka)) [] ms) with
  | Some (ks, gs) => akobsb (ks ++ [apackA gs (PK ka) ag]) xs
  | None => false
  end.
Theorem atable_ok pre apre i n ms g ag xs : Forall2 Rv pre apre -> Rv g ag -> atable (ladT nl) apre i n ms ag xs = true ->
  match pack ka pre (schedule ka i n (L6K ka) [] ms) with
  | Some (ks, gs) => kobsb (ks ++ [packA gs (PK ka) g]) xs
  | None => false
  end = true.
Proof.
  intros H1 H2 H. unfold atable in H. destruct (apack apre _) as [[ks' gs']|] eqn:EA; [|discriminate].
  destruct (apack_ok _ _ (asched_ok ms i n (L6K ka) (A6 (PK ka)) [] [] eq_refl (Forall2_nil _)) _ _ _ _ H1 EA) as (ks & gs & -> & K1 & K2).
  refine (akobsb_ok _ _ _ xs H). apply Forall2_app; [exact K1|]. constructor; [apply apackA_ok; assumption|constructor].
Qed.
End Tab.
End lin3perf_tab.

Module lin3e331_read.
Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e36_res lin3e92_inv lin3e83_law lin3e111_item lin3e123_tg lin3e123_chk lin3e9_inv lin3e109_gh
 lin3e331_pack lin3e33_trunc lin3e26_step lin3e108_l1s.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lead ka nn t G :=
 map (fun j => Z.to_N (tokJ ka (i0K ka+(nn-2)) j - 2)) (seq 3 (t-1)) ++ [G].
Lemma lead_ok ka nn t G R : 3<=ka -> expOK (i0K ka+(nn-2)) (t+1) ->
 rrOf ka nn t G [] R = trailR (lead ka nn t G) (den R 0inf).
Proof.
 intros K E. unfold rrOf,lead. rewrite trailR_app,map_map. cbn [trailR lin3e33_trunc.runsT].
 f_equal. apply map_ext_in. intros j J. apply in_seq in J.
 cbv beta. unfold fB. pose proof (tok_div3 ka K (i0K ka+(nn-2)) j ltac:(lia)
   ltac:(unfold expOK in *;lia)). unfold PK in *. lia.
Qed.
Lemma matches ks xs : kobsb ks xs=true -> Forall2 inItB (letters ks) (map toIt xs).
Proof.
 intro H. destruct (kobsb_ok ks xs H) as [ys [M ->]].
 unfold letters. rewrite <- (map_map toS XO ks). generalize dependent ys.
 generalize (map toS ks). clear. intros os ys H.
 induction H; cbn [map]; constructor; assumption.
Qed.
Theorem read_generated ka nn t g os R ks post xs :
 3<=ka -> expOK (i0K ka+(nn-2)) (t+1) ->
 pack ka (lead ka nn t g) os = Some (ks,post) ->
 kobsb ks xs=true ->
 rrOf ka nn t g [] (runsL ka os R) =
 itemsV (letters ks) (trailR post (den R 0inf)) /\
 Forall2 inItB (letters ks) (map toIt xs).
Proof.
 intros K E P C. rewrite lead_ok by assumption.
 exact (conj (pack_ok ka os _ _ _ R P) (matches _ _ C)).
Qed.
End lin3e331_read.

Module lin3e332_append.
Import lin3e35_kap lin3e36_res lin3e37_lean lin3e331_unit lin3e108_l1s lin3e332_fast lin3e331_read lin3e331_pack lin3e332_schedule.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma postpend ka ms : forall i t G os more,
 trlO ka i t G (os++more) ms = trlO ka i t G os ms ++ more.
Proof.
 induction ms as [|[m [k|]] ms IH]; intros; cbn [trlO]; [reflexivity| |];
 rewrite <- IH; reflexivity.
Qed.
Lemma pack_last ka os : forall pre ks pending g gs,
 pack ka pre os = Some (ks,pending) ->
 pack ka pre (os++[OFull (g,gs)]) = Some (ks++[packA pending (PK ka) g],gs).
Proof.
 induction os as [|[[x xs]|[|k] j t x xs] os IH]; intros pre ks pending g gs H;
 cbn [pack] in H; try discriminate.
 - injection H as <- <-. reflexivity.
 - destruct (pack ka xs os) as [[ys z]|] eqn:E; [|discriminate].
   injection H as <- <-. cbn [app pack]. rewrite (IH _ _ _ g gs E). reflexivity.
 - destruct (pack ka xs os) as [[ys z]|] eqn:E; [|discriminate].
   injection H as <- <-. cbn [app pack]. rewrite (IH _ _ _ g gs E). reflexivity.
Qed.
Lemma lead_eq ka nn t g :
 lead ka nn t g = map (send ka (i0K ka+(nn-2))) (seq 3 (t-1))++[g].
Proof. unfold lead,send. f_equal. apply map_ext. intro j. now rewrite quick_eq. Qed.
Lemma reset_G ka G ms : ms<>[] -> trlG ka G ms = L6K ka.
Proof.
 assert (A:forall l, trlG ka (L6K ka) l=L6K ka) by (induction l;auto).
 destruct ms; [contradiction|]. intros _. apply A.
Qed.
End lin3e332_append.

Module lin3e456_land.
Import lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e76_stop lin3e106_ev lin3e106_link lin3e140_dth lin3e140_gap lin3e72_join
 lin3e196_num lin3e65_const.
Local Open Scope Z_scope.
Lemma sector (F p z a L V T : Z) :
  21 <= a -> p = 46*a+12 -> 15*p <= L -> 4096*(3*L+1) <= F ->
  -61*L-1540*a-480 <= 10*z -> z <= -6*L-154*a-140 -> 0 <= V -> V <= 8*F ->
  15*T = 22*F^2 - 120*(2*p+4+3)*(F+1) - 127 - 30*F*(80*a+28-8*p-30)
        + 5*(3*(64*z+416*L+8888*a+2714) + 3*(V-80*a-26) + 2*F+60*p+238)+90 ->
  4*F^2+100*F <= 3*T <= 5*F^2-100*F.
Proof.
 intros.
 assert (A:120*(2*p+4+3)*(F+1)<=F*(F+1)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:0<=120*(2*p+4+3)*(F+1)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (C:30*F*(80*a+28-8*p-30)<=30*F*0) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (D:30*F*(-F)<=30*F*(30*(80*a+28-8*p-30))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (E:1000000*F<=F*F) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (F*(F+1)) with (F^2+F) in A by ring.
 replace (30*F*(-F)) with (-30*F^2) in D by ring.
 replace (30*F*(30*(80*a+28-8*p-30))) with (30*(30*F*(80*a+28-8*p-30))) in D by ring.
 replace (F*F) with (F^2) in E by ring. lia.
Qed.
Theorem landing_sector m b : Nat.odd m=true ->
  scale m^2 <= 3*landing m b <= 2*scale m^2.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  pose proof (tA_mod4 (S m) (seqL m) Hm He HR _ HF) as M.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & V1 & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (LB:4*scale m^2+100*scale m<=3*tAzE (seqL m)<=5*scale m^2-100*scale m).
  { eapply sector;[exact A|exact P|exact L|lia|exact Z0|exact Z1| | |exact ET];lia. }
  pose proof (a2L_lb m b) as D. destruct (a2_even_bound m b Ho) as [UB R].
  unfold landing. rewrite scale_square, (tAS_oddm m E). unfold eAz,sizeC,qS in *.
  rewrite aL_S. lia.
Qed.
End lin3e456_land.

Module lin3e453_spec.
Import lin3e12_place Znumtheory Zpow_facts lin3r_rules lin3r_round lin3t_lang lin3k_phi lin3d25_train lin3d27_death lin3e35_kap lin3e72_ind lin3e9_inv
 lin3c3_marker lin3e96_ind lin3e50_sweep lin3e137_emp lin3e13_turn lin3e452_exit.
Local Open Scope Z_scope.
Definition last_side ka g Z :=
 [S1]^^6 *> [S0]^^(6*Lp (PK ka)) *>
 trainR (dtr (PK ka)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z).
Lemma plain_spec m Fb X g Z st cs :
 let ka:=(S m+2)%nat in
 specL m Fb=Some (st,cs) -> (2<=X)%N -> (cs<=X-2)%N ->
 plain_return ka (Lres m Fb) X g Z -[tm]->*
 lin3e50_sweep.rden st (LbotL m Fb)
   ([S0]^^(N.to_nat (X-2-cs)) *> last_side ka g Z).
Proof.
 intros ka ES H C.
 set (r0:=[S0]^^(6*Lp (PK ka)) *>
   trainR (dtr (PK ka)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z)).
 assert (A:Forall (fun Y=>(2<=Y)%N) [X]) by (constructor;[exact H|constructor]).
 pose proof (e13_trail [] X [] [Tp] r0 (Forall_nil _) eq_refl A) as B.
 change (rs (tl0 (lin3w_episodes.fw (btoks [X]) [Tp])) r0=
    [S0]^^(N.to_nat (X-2)) *> last_side ka g Z) in B.
 replace (N.to_nat (X-2)) with (N.to_nat cs+N.to_nat (X-2-cs))%nat in B by lia.
 rewrite zeros_split in B.
 assert (F:Forall (le 2) (btoks [X])) by (apply btoks_ge2;exact A).
 replace (plain_return ka (Lres m Fb) X g Z) with
   (lin3w_wipe.CHr (Lres m Fb) (btoks [X]) [Tp] r0).
 2:{ unfold plain_return,lin3w_wipe.CHr,r0. cbn [rs rc].
     replace (6*Lp (PK ka)+2)%nat with (S (S (6*Lp (PK ka)))) by lia. reflexivity. }
 unfold Lres,specL,LbotL in *. destruct (Nat.even m).
 - exact (end2_odd (S m) (seqL m) Fb st cs _ [Tp] r0 _ ES F eq_refl B).
 - exact (end2_even (seqL m) (FbStop m Fb) st cs _ [Tp] r0 _ ES F eq_refl B).
Qed.
End lin3e453_spec.

Module lin3e453_pinch.
Import Znumtheory Zpow_facts lin3r_rules lin3k_phi lin3d25_train lin3d38_level0 lin3e23_body lin3e35_kap lin3e35_hcr lin3e36_res lin3e36_resK
 lin3e21_res lin3c3_marker lin3e17_any lin3e84_seq lin3e91_sweep lin3e96_ind lin3e16_turn lin3e140_dth lin3e140_gap lin3e452_exit lin3e140_val
 lin3e453_spec lin3e93_sweep.
Local Open Scope Z_scope.
Definition empty_pinch m Fb r :=
 Barr0 (retS (map N.to_nat (pinchK m))
   ([S0]^^(Z.to_nat (a2L m Fb)) *> mk6 *>
    [S0]^^(6 * Lp (qS m - 1)) *> trainR (lin3e51_wake.dts (qS m - 1))
    (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (gd2L m Fb)) *> r))).
Theorem pinch_one m Fb1 X0 g Z :
 let ka:=(S m+2)%nat in
 (2<=X0)%N ->
 30*(Z.of_N X0-6)=L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka))
   (kpZ (P0K ka) (kcK ka)) (kcK ka)
   (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m-1))) ->
 12*Z.of_nat (qS m)<=gd2L m Fb1 /\
 progress tm (plain_return ka (Lres m Fb1) X0 g Z)
   (empty_pinch m Fb1 (last_side ka g Z)).
Proof.
 intros ka HX EL. destruct (specL_form m Fb1) as (ES & HZ & H1 & HL).
 pose proof (plain_spec m Fb1 X0 g Z _ _ ES HX) as RS.
 pose proof (gapL m Fb1 X0 EL) as HG. pose proof (valL m Fb1) as HV.
 assert (Ed : gd2L m Fb1 = Z.of_N X0 - 6 - needL m Fb1).
 { unfold gd2L. cbv zeta. unfold ka in EL. rewrite <- EL. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
 split;[lia|]. unfold empty_pinch. rewrite Ed.
  assert (Hq : (2 <= qS m)%nat) by (unfold qS; lia).
  assert (Hh : (hL m <= 1)%nat) by (unfold hL; destruct (Nat.even m); lia).
  pose proof (lin3e93_sweep.p4_eq (S (qS m))) as EP.
  assert (HP4 : 0 < 4 ^ Z.of_nat (S (qS m))) by (apply Z.pow_pos_nonneg; lia).
  assert (HP : 0 <= (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m))) by (rewrite EP; nia).
  assert (Hc : (4 <= X0 - 2)%N) by (unfold needL in HG; lia).
  specialize (RS Hc). rewrite LbotL_pin in RS.
  set (G := (X0 - 2 - 4)%N) in *.
  set (Iv := Ew (ZL m Fb1) - Z.of_nat (hL m) * lin3e93_sweep.p4 (S (qS m)) - Z.of_N G).
  assert (Eg : lin3e136_gap.gdead (qS m) Iv = Z.of_N X0 - 6 - needL m Fb1).
  { unfold lin3e136_gap.gdead, Iv, needL, G. lia. }
  set (r:=last_side ka g Z) in *.
  destruct (death_pinch (qS m) (hL m) (ZL m Fb1) (nsL m Fb1) G (map N.to_nat (pinchK m)) r Hq HZ HL H1 Hh (lin3e91_sweep.pinchK_ge2 m) HV
              ltac:(unfold needL, G in *; lia) ltac:(fold Iv; rewrite Eg; unfold needL in *; lia)) as (X & HX2 & EX & RD).
  fold Iv in RD. rewrite Eg in RD.
  assert (Ea : a2L m Fb1 = Z.of_nat X - 2) by (unfold a2L; lia).
  replace (Z.to_nat (a2L m Fb1)) with (X - 2)%nat by lia.
  exact (evstep_progress_trans _ _ _ _ RS RD).
Qed.
End lin3e453_pinch.

Module lin3e455_op.
Import lin3k_phi lin3b1_jump lin3e51_sweepv lin3e17_val lin3e35_kap lin3e453_spec lin3d25_train lin3e83_law lin3e332_fast lin3e51_vseg lin3e123_tg
 lin3e123_chk.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lastA ka g := OA (dtsN (S (PK ka))) (N.of_nat g).
Lemma as_A ka g r : last_side ka g r=objsV [lastA ka g] r.
Proof.
 unfold last_side,lastA. rewrite dts_train by (unfold PK;lia).
 cbn [objsV dtsN map trainR]. rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (PK ka)))) with (6*Lp (PK ka)) by lia. reflexivity.
Qed.
Local Opaque gapb quick tokJ.
End lin3e455_op.

Module lin3e456_cap.
Import lin3k_phi lin3e16_child lin3e35_kap lin3e35_cst lin3e72_ind lin3e76_gap lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e95_end
 lin3e72_join lin3e96_ind lin3b1_jump lin3e137_end lin3e140_dth lin3e16_turn lin3e140_gap lin3e196_num lin3e138_carry lin3e93_sweep.
Local Open Scope Z_scope.
Lemma need_floor m b : -scale m <= needL m b.
Proof.
 destruct (specL_form m b) as (_ & _ & _ & E).
 pose proof (Ew_lb (ZL m b)) as D. rewrite E,scale_q in D.
 unfold needL,hL. rewrite p4_eq,scale_q. assert (0<=scale m) by (rewrite <-scale_q;apply Z.pow_nonneg;lia).
 destruct (Nat.even m); lia.
Qed.
Theorem gap_cap m b : gd2L m b <= scale m ^ 2.
Proof.
  unfold gd2L. cbv zeta. set (ka := (S m + 2)%nat). destruct (gap_form m) as (F & A & B & Eq & E & E4 & _ & HA & HB & HP & _). fold ka in Eq, E, E4, HP.
  pose proof (need_floor m b) as D. rewrite <-scale_q,Eq,E4 in *. rewrite E.
  pose proof (Z.mul_le_mono_nonneg_l A (50*F) F ltac:(lia) (proj2 HA)) as HFA. pose proof (Z.mul_le_mono_nonneg_l 1000 F F ltac:(lia) ltac:(lia)) as HFF.
  clear -HFA HFF D HB HP. replace ((4*F)^2) with (16*(F*F)) by ring. replace (F*(50*F)) with (50*(F*F)) in HFA by ring. lia.
Qed.
End lin3e456_cap.
