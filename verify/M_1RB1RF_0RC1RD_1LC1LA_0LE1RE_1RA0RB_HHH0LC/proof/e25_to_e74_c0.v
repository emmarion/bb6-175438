(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb c6_to_m1_ucert d20_to_d39_inst
 d26_to_e65_const d27_to_e65_tail d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc d42_to_e55_reent e12_to_e17_bval e16_to_e16_chk e17_to_f74_low
 e19_to_e21_chk e22_to_e122_dig e22_to_e23_val2 e22_to_e55_even e26_to_e485_digits e29_to_e55_aoff e29_to_e67_alg e55_to_e63_step e56_to_e57_ev
 e67_to_e72_word e68_to_e71_cert m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e56_k4.
Import lin3e23_val3 lin3e56_memo.
Module M := lin3e25_memo3.
Definition lv4 : Lv := mkLv 978 c_e3 gA_e3 gB_e3 NA_e3 M.TkA M.TkB M.gSB M.gSA 26 20.
End lin3e56_k4.

Module lin3e70_alg.
Import lin3b1_jump lin3d25_window lin3e16_child lin3e19_cert lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e23_seq lin3e55_off lin3e55_chk
 lin3e65_child lin3e70_child lin3e70_chk.
Local Open Scope Z_scope.
Definition cnC (M q : nat) (tb : bool) : Z :=
  if tb then 2 + Z.of_N (lin3s7_blk.cellsW (frW M)) + 4 + qKz (q - 1)
  else 2 + Z.of_N (lin3s7_blk.cellsW (frW M)) + 4 + Z.of_N (6 * LpF (q - 1) - 4) + 4 + qKz (q - 1 - 1).
Definition tbE (M : nat) (G : N) : bool := (T0F M G mod 4 =? 0).
Lemma cntE_G M q G : cntE M q G = Z.of_N G + cnC M q (tbE M G).
Proof. unfold cntE, cnC, tbE, tailF. cbv zeta. destruct (T0F M G mod 4 =? 0); cbn [tS tG tq]; lia. Qed.
Definition mCE (p : nat) : Z := mRzF p 0.
Lemma mRzF_lin p e : mRzF p e = mCE p - 15 * e.
Proof. unfold mCE, mRzF, mReN, cstepN. lia. Qed.
Definition LkE (p : nat) (c : cst) (tb : bool) : Z :=
  6 * (cnC (S (S p)) p tb + UoN (S (S p)) + Z.of_N (6 * LpF p) * 4 - 4 * lin3d39_inst.betaN (S p)
       - lin3s2_train.pw2 (S (S p)) + lin3d39_inst.cAN (S (S p)) + cUA c - UoN (S p) - WA p + cCA c + cUB c + mCE p + 1
       - UoN p - lin3m2_rcfg.KturnF (p - 1))
  - 6 * KdmE p + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 226
  - 3 * (cO (4 * p + 11) 0 + Z.of_nat (debc (2 * p + 4)) + (lin3e16_chk.U16c (2 * p + 4) 4 - 4)
         + Z.of_N (lin3s7_blk.cellsW (blkFast (S (S p) + p + 3) 0)) + Z.of_nat (lin3m3_ovf.cOvN (S (S p) + p + 3))).
Theorem lock_algE p c k gA0 gB0 : (1 <= k)%nat ->
  0 <= cUA c + zA p c gA0 gB0 k ->
  0 <= eBpF p c k gA0 gB0 (eE p c k gA0 gB0) + cUB c ->
  0 <= mmemZ (p - 1) (e2E p c k gA0 gB0) ->
  0 <= UoN (S (S p)) + st2E p c k gA0 gB0 ->
  5 <= aE p c k gA0 gB0 ->
  KdmE p <= st3E p c k gA0 gB0 (hbE p c k gA0 gB0) ->
  N15E p c k gA0 gB0 - tpE15 p c k gA0 gB0 = 5 * (LkE p c (tbE (S (S p)) (G2E p c k gA0 gB0)) + 6 * IZ c gA0 gB0).
Proof.
  intros Hk HG HB Hm HS Ha HK.
  destruct k as [|k']; [lia|].
  pose proof (cb_inv p c gA0 gB0 k') as EI. pose proof (zA_S p c gA0 gB0 k') as ES. unfold stA in ES. unfold IZ in *.
  set (kk := S k') in *.
  assert (E1 : eE p c kk gA0 gB0 = cUA c - UoN (S p) + zA p c gA0 gB0 kk).
  { unfold eE, GsF. rewrite Z2N.id by lia. lia. }
  assert (E2 : e2E p c kk gA0 gB0 = cUB c + eBpF p c kk gA0 gB0 (eE p c kk gA0 gB0) - UoN p - lin3m2_rcfg.KturnF (p - 1)).
  { unfold e2E, GBE, GBF. rewrite Z2N.id by lia. lia. }
  assert (E2b : eBpF p c kk gA0 gB0 (eE p c kk gA0 gB0) =
                4 * zB p c gA0 gB0 k' + (mCE p - 15 * eE p c kk gA0 gB0 + 1 - WB p) + cCB c).
  { unfold eBpF. rewrite mRzF_lin. unfold kk. replace (S k' - 1)%nat with k' by lia. reflexivity. }
  assert (E3 : Z.of_N (hME p c kk gA0 gB0) =
               lin3s2_train.pw2 (p - 1) - lin3d39_inst.cAN (p - 1) - 3 * e2E p c kk gA0 gB0).
  { unfold hME, hMzF. rewrite Z2N.id by lia. unfold mmemZ. lia. }
  assert (E4 : st2E p c kk gA0 gB0 = 4 * (4 * eE p c kk gA0 gB0 + Z.of_N (6 * LpF p) - lin3d39_inst.betaN (S p))
               + (Z.of_N (hME p c kk gA0 gB0) - lin3s2_train.pw2 (S (S p))) + lin3d39_inst.cAN (S (S p))).
  { reflexivity. }
  assert (E5 : Z.of_N (G2E p c kk gA0 gB0) = UoN (S (S p)) + st2E p c kk gA0 gB0).
  { unfold G2E, G1F. rewrite Z2N.id by lia. reflexivity. }
  assert (E6 : forall h, st3E p c kk gA0 gB0 h =
               4 * e2E p c kk gA0 gB0 + (Z.of_N h - lin3s2_train.pw2 (p - 1)) + lin3d39_inst.cAN (p - 1)).
  { intro h. reflexivity. }
  assert (E7 : Z.of_N (hbE p c kk gA0 gB0) = aE p c kk gA0 gB0 - 2) by (unfold hbE; lia).
  assert (E8 : Z.of_N (FbT p c kk gA0 gB0 (hbE p c kk gA0 gB0)) =
               st3E p c kk gA0 gB0 (hbE p c kk gA0 gB0) - KdmE p).
  { unfold FbT. rewrite Z2N.id by lia. reflexivity. }
  pose proof (cntE_G (S (S p)) p (G2E p c kk gA0 gB0)) as E9.
  assert (E10 : aE p c kk gA0 gB0 = EvEF (S (S p)) p (G2E p c kk gA0 gB0) + cntE (S (S p)) p (G2E p c kk gA0 gB0) - 4
                + 2 * Z.of_nat (S (S p) + p + 3) + 16).
  { unfold aE, aF, cntE. cbv zeta. lia. }
  unfold N15E, tpE15, LkE, lifeF.
  rewrite (E6 0%N), E8, (E6 (hbE p c kk gA0 gB0)), E7. change (Z.of_N 0) with 0.
  set (RR := UcR (2 * p + 4) (YzL p c kk gA0 gB0 - 8 * Z.of_nat p - 30) 4).
  set (tb := tbE (S (S p)) (G2E p c kk gA0 gB0)) in *. set (cn := cnC (S (S p)) p tb) in *.
  set (ev := EvEF (S (S p)) p (G2E p c kk gA0 gB0)) in *.
  set (ce := cntE (S (S p)) p (G2E p c kk gA0 gB0)) in *.
  set (ae := aE p c kk gA0 gB0) in *. set (g2 := Z.of_N (G2E p c kk gA0 gB0)) in *.
  set (s2 := st2E p c kk gA0 gB0) in *. set (hm := Z.of_N (hME p c kk gA0 gB0)) in *.
  set (e2 := e2E p c kk gA0 gB0) in *. set (e0 := eE p c kk gA0 gB0) in *.
  set (eb := eBpF p c kk gA0 gB0 e0) in *.
  set (za := zA p c gA0 gB0 kk) in *. set (zb := zB p c gA0 gB0 k') in *. set (za0 := zA p c gA0 gB0 k') in *.
  set (FFv := FF (2 * p + 4)). set (co := cO (4 * p + 11) 0).
  set (cb := lin3s7_blk.cellsW (blkFast (S (S p) + p + 3) 0)).
  set (L6 := Z.of_N (6 * LpF p)) in *.
  set (U2 := UoN (S (S p))) in *. set (U1 := UoN (S p)) in *. set (U0 := UoN p) in *.
  set (b1 := lin3d39_inst.betaN (S p)) in *. set (pm := lin3s2_train.pw2 (p - 1)) in *. set (cm := lin3d39_inst.cAN (p - 1)) in *.
  set (p2 := lin3s2_train.pw2 (S (S p))) in *. set (c2 := lin3d39_inst.cAN (S (S p))) in *.
  set (kt := lin3m2_rcfg.KturnF (p - 1)) in *. set (kd := KdmE p) in *. set (u16 := lin3e16_chk.U16c (2 * p + 4) 4) in *. set (mc := mCE p) in *.
  set (wa := WA p) in *. set (wb := WB p) in *.
  set (cov := lin3m3_ovf.cOvN (S (S p) + p + 3)).
  clearbody RR cn ev ce ae g2 s2 hm e2 e0 eb za zb za0 FFv co cb L6 U2 U1 U0 b1 pm cm p2 c2 kt kd mc wa wb cov u16.
  clear - EI ES E1 E2 E2b E3 E4 E5 E9 E10. lia.
Qed.
End lin3e70_alg.

Module lin3e70_next.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_frame lin3d18_comp lin3d18_lock lin3d20_eA
 lin3d24_leftend lin3d25_comp lin3d26_hand lin3d36_late lin3d38_level0 lin3d44_partial lin3e23_body lin3e23_seq lin3e25_body lin3e57_ev lin3e57_fun
 lin3e65_tail lin3e65_use lin3e65_const lin3e67_pre lin3e67_next.
Local Open Scope Z_scope.
Definition PreI (K1 : list nat) (Q : nat) (tA : N) (t : N) (e : Z) : Prop := forall (G : nat) X, Fin X ->
  exists sf nf gf, (sf <= 2 * Lp Q)%nat /\ Z.of_nat gf = UO Q lin3t_round.t1 sf + e /\
    Z.of_nat nf + 3 * Z.of_nat sf = Z.of_N tA - 6 /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1 ++ KA)) nf (enc (phiO Q sf)) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Section NextG.
Variables (m : nat) (K1n : list nat) (tp tA : N).
Local Notation Q := (pk (S m)).
Local Notation p' := (pk (S m) - 1)%nat.
Hypothesis HK1 : Forall (le 2%nat) K1n.
Hypothesis Htp : (3 <= tp)%N.
Hypothesis HtA : (3 <= tA)%N.
Hypothesis PB : PreI K1n Q tA tp (eBk (S m)).
Hypothesis PA : PreI K1n Q tA tA (eAk (S m)).
Hypothesis LBA : Z.of_N tp - Z.of_N tA = eBk (S m) - eAk (S m).
Hypothesis HzA : 0 <= Uout (pk (S m)) + zAk m.
Hypothesis HzB2 : gapB m <= 2 ^ muZ (pk (S m)).
Definition KAg : list nat := [2%nat; N.to_nat tp] ++ K1n.
Definition KBg : list nat := [2%nat; tokB1 m; 2%nat; N.to_nat tA] ++ K1n.
Local Notation gAn' := (lin3e67_next.gAn' m).
Local Notation gBn' := (lin3e67_next.gBn' m).
Local Notation HBn := (lin3e67_next.HBn m).
Lemma SpQg : S p' = Q. Proof. pose proof (pk_ge (S m)). lia. Qed.
Lemma HBn_valg : Z.of_nat HBn = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof.
  unfold lin3e67_next.HBn, mA. rewrite SpQg.
  assert (E : eA p' gAn' gBn' 0 = zAk m).
  { unfold eA. cbn [eAB fst]. unfold eA0. rewrite SpQg. unfold lin3e67_next.gAn'. lia. }
  rewrite E. pose proof (gSB_locked m) as G. unfold aL in G.
  assert (0 <= 2 ^ muZ Q) by (apply Z.pow_nonneg; lia).
  rewrite mmem_S; [lia|]. rewrite <- G. lia.
Qed.
Lemma hA_valg : Z.of_nat (tokB1 m - 2) = Hblank Q (eAk (S m)) 1 gAn'.
Proof.
  pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  assert (H2 : (2 <= tokB1 m)%nat) by (unfold tokB1; lia).
  destruct (level_closed m) as (_ & _ & _ & HAe & _). cbv zeta in HAe.
  pose proof (cA_closed m) as HcA. unfold cA in HcA.
  unfold Hblank, lin3e67_next.gAn'. change (gterm 1) with 24. rewrite HAe. unfold zAk, aL in *. lia.
Qed.
Lemma runB_g (r : side) : Fin r ->
  Barr0 (retS KAg ([S0]^^HBn *> r)) -[tm]->+
  cfgR (ls 0inf (KBg ++ KA)) 2 (enc (phiO p' (fresh p'))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gBn' *> r).
Proof.
  intro Hr.
  destruct (PB HBn r Hr) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (level_closed m) as (_ & _ & _ & _ & HBe & _). cbv zeta in HBe.
  pose proof HBn_valg as EH.
  pose proof (tailB_run m (N.of_nat sf) (N.of_nat nf) (N.of_nat gf) (N.of_nat HBn) (ls 0inf (K1n ++ KA)) r
                (LateComp_all (S m) ltac:(lia)) ltac:(rewrite Nat2N.id; exact HsL)
                ltac:(rewrite Nat2N.id; lia) ltac:(lia)) as R2.
  rewrite !Nat2N.id in R2.
  assert (ET : tokB3 (N.of_nat sf) (N.of_nat nf) = N.to_nat tA) by (unfold tokB3; lia).
  rewrite ET in R2.
  change (ls 0inf (KBg ++ KA)) with (ls 0inf ((2%nat :: tokB1 m :: (2%nat :: N.to_nat tA :: K1n)) ++ KA)).
  rewrite (ls_two 0inf 2 (tokB1 m) (2%nat :: N.to_nat tA :: K1n) KA).
  rewrite (ls_two 0inf 2 (N.to_nat tA) K1n KA).
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma runA_g (r : side) : Fin r ->
  Barr0 (retS KBg r) -[tm]->+
  cfgR (ls 0inf (KAg ++ KA)) 2 (enc (phiO Q (fresh Q))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gAn' *> mk6 *> r).
Proof.
  intro Hr.
  assert (HX : Fin (mk6 *> r)) by (apply Fin_app; exact Hr).
  change (retS KBg r) with (retS (2%nat :: tokB1 m :: ([2%nat; N.to_nat tA] ++ K1n)) r).
  rewrite retS_two.
  destruct (PA (tokB1 m - 2)%nat (mk6 *> r) HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (sA_range (S m)) as [S1 S2]. destruct (U_eA (S m)) as [U1 U2].
  destruct (regimes (S m)) as (HT & _).
  pose proof (pk_ge (S m)) as HQ.
  destruct (child_comp1 Q (eAk (S m)) sf nf (sA (S m)) gf (tokB1 m - 2) gAn' (ls 0inf (K1n ++ KA)) (mk6 *> r)
              ltac:(lia) HsL HT (eA_mod4 (S m)) ltac:(lia) U1 ltac:(lia) (C1_at_sA (S m)) Eg hA_valg) as (mm & Hm & R2).
  rewrite (Vreg_lin Q nf sf HsL) in Hm.
  assert (ES : Sc Q = eAk (S m) - dk (S m)) by (unfold eAk; lia).
  assert (EF : Fc Q = eBk (S m) + 3 * eAk (S m) - 24 - dk (S m)) by (unfold eBk; lia).
  assert (Etok : (3 + mm)%nat = N.to_nat tp).
  { rewrite ES, EF in Hm. clear - Hm EN LBA Htp. lia. }
  rewrite Etok in R2.
  change (ls 0inf (KAg ++ KA)) with (ls 0inf ((2%nat :: N.to_nat tp :: K1n) ++ KA)).
  rewrite (ls_two 0inf 2 (N.to_nat tp) K1n KA).
  eapply progress_trans; [exact R1 | exact R2].
Qed.
Theorem memo_nextG :
  Forall (le 2%nat) KAg /\ Forall (le 2%nat) KBg /\
  (forall NAx, MemoAf p' KAg KBg gAn' NAx) /\ (forall NBx, MemoBf p' KAg KBg gAn' gBn' NBx) /\
  (forall NB0, (HBn <= NB0)%nat -> MemoB0f p' KAg KBg gAn' gBn' NB0) /\
  Z.of_nat HBn = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - unfold KAg. cbn [app]. apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact HK1.
  - unfold KBg. cbn [app]. apply Forall_cons; [apply le_n|]. apply Forall_cons; [unfold tokB1; lia|].
    apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact HK1.
  - intros NAx n v Hv _. apply progress_evstep. rewrite SpQg.
    exact (runA_g ([S0]^^n *> v) (Fin_pow n v Hv)).
  - intros NBx n v Hv _. apply progress_evstep. fold HBn.
    exact (runB_g (mk6 *> [S0]^^n *> v) (Fin_app mk6 _ (Fin_pow n v Hv))).
  - intros NB0 HN n v Hv Hn. apply progress_evstep. fold HBn.
    pose proof (runB_g ([S0]^^(n - HBn) *> v) (Fin_pow _ v Hv)) as R.
    assert (E : forall a b, [S0]^^a *> [S0]^^b *> v = [S0]^^(a + b) *> v)
      by (intros a b; rewrite lpow_add, Str_app_assoc; reflexivity).
    rewrite !E in R.
    assert (HgH : (gBn' <= HBn)%nat).
    { pose proof HBn_valg as EH. unfold lin3e67_next.gBn'. pose proof HzB2. lia. }
    replace (HBn + (n - HBn))%nat with n in R by lia.
    replace (gBn' + (n - HBn))%nat with (n - (HBn - gBn'))%nat in R by lia.
    exact R.
  - exact HBn_valg.
Qed.
End NextG.
End lin3e70_next.

Module lin3e70_step.
Import lin3d16_seeds lin3d25_comp lin3d26_debris lin3e23_body lin3e23_seq lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const
 lin3e67_next lin3e67_step lin3e67_lock lin3e70_chk lin3e70_alg lin3e70_next.
Local Open Scope Z_scope.
Section StepE.
Variables (m : nat) (w : EWit) (l : Lv).
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (kOf l).
Local Notation Qn := (4 * lp l + 11)%nat.
Definition tAzE : Z := N15E p c kk gA gB / 15 + 6.
Definition tpzE : Z := tAzE + eBz m - eAz m.
Definition evenC : bool :=
  Nat.eqb Qn (pk (S m)) && evC p c kk gA gB (lNA l) 0 &&
  evT p c kk gA gB w (Z.to_N tpzE) && evT p c kk gA gB w (Z.to_N tAzE) && chC p c kk gA gB w &&
  roomE p c kk gA gB (Z.to_N tpzE) && roomE p c kk gA gB (Z.to_N tAzE) &&
  (15 * (tAzE - 6) =? N15E p c kk gA gB) &&
  (0 <=? lin3s9_uo.UoQ Qn + zAk m) &&
  (lin3s9_uo.UoQ (Qn - 1) - lin3s13_konst.KturnF13 (Qn - 1) =? -4) && (gBk m <=? lin3s2_train.pw2 Qn).
Definition lockEB : bool := 15 * tAzE - tpE15 p c kk gA gB =? 15 * eAz m.
Definition reTokE : N := Z.to_N (3 + mRE p c kk gA gB).
Definition nTkAe : list N := [2%N; Z.to_N tpzE] ++ [2%N; reTokE] ++ deb p c gA gB kk ++ lTkA l.
Definition nTkBe : list N := [2%N; Z.to_N (tokB1Z m); 2%N; Z.to_N tAzE] ++ [2%N; reTokE] ++ deb p c gA gB kk ++ lTkA l.
Definition nextE : Lv :=
  mkLv (4 * p + 10) (cstF (4 * p + 10)) (lin3s9_uo.UoQ Qn + zAk m) (gBk m) (WB (4 * p + 10) - 2) nTkAe nTkBe
       (Z.to_N (lin3s2_train.pw2 Qn + 1200 * aL m + 676)) (Z.to_N (WB (4 * p + 10) - 2)) 0 0.
End StepE.
Lemma lockEB_ok m l : 15 * tAzE l - tpE15 (lp l) (lc l) (kOf l) (lgA l) (lgB l) = 15 * eAz m -> lockEB m l = true.
Proof. unfold lockEB. intro H. apply Z.eqb_eq. exact H. Qed.
Lemma lockEB_eq m l : lockEB m l = true -> 15 * tAzE l - tpE15 (lp l) (lc l) (kOf l) (lgA l) (lgB l) = 15 * eAz m.
Proof. unfold lockEB. intro H. apply Z.eqb_eq. exact H. Qed.
Lemma evT_3 p c k gA gB w t : evT p c k gA gB w t = true -> (3 <= t)%N.
Proof. unfold evT. intro H. do 3 (apply andb_prop in H as [H _]). apply N.leb_le in H. exact H. Qed.
Theorem stepE0 m w l : lvSt l -> NumL l -> evenC m w l = true -> lockEB m l = true -> lvSt (nextE m l) /\ NumL (nextE m l).
Proof.
  intros (HKA & HKB & MA & MB & _) (Hp & HgA & HgB & HC) HB HLk.
  unfold evenC in HB. do 10 (apply andb_prop in HB as [HB ?]).
  apply lockEB_eq in HLk.
  apply Nat.eqb_eq in HB. rename HB into EQ.
  match goal with Hx : evC _ _ _ _ _ _ _ = true |- _ => rename Hx into HC0 end.
  match goal with Hx : evT _ _ _ _ _ _ (Z.to_N (tpzE m l)) = true |- _ => rename Hx into TB end.
  match goal with Hx : evT _ _ _ _ _ _ (Z.to_N (tAzE l)) = true |- _ => rename Hx into TA end.
  match goal with Hx : chC _ _ _ _ _ _ = true |- _ => rename Hx into HCh end.
  match goal with Hx : roomE _ _ _ _ _ (Z.to_N (tpzE m l)) = true |- _ => rename Hx into RB end.
  match goal with Hx : roomE _ _ _ _ _ (Z.to_N (tAzE l)) = true |- _ => rename Hx into RA end.
  match goal with Hx : (15 * (tAzE l - 6) =? _) = true |- _ => apply Z.eqb_eq in Hx; rename Hx into LN end.
  match goal with Hx : (_ =? -4) = true |- _ => apply Z.eqb_eq in Hx; rename Hx into HU4 end.
  match goal with Hx : (gBk m <=? _) = true |- _ => apply Z.leb_le in Hx; rename Hx into HzB2 end.
  match goal with Hx : (0 <=? lin3s9_uo.UoQ _ + zAk m) = true |- _ => apply Z.leb_le in Hx; rename Hx into HzA end.
  set (p := lp l) in *. set (c := lc l) in *. set (gA := lgA l) in *. set (gB := lgB l) in *. set (kk := kOf l) in *.
  pose proof (evT_3 _ _ _ _ _ _ _ TB) as T3p. pose proof (evT_3 _ _ _ _ _ _ _ TA) as T3a.
  assert (Etp : Z.of_N (Z.to_N (tpzE m l)) = tpzE m l) by lia.
  assert (EtA : Z.of_N (Z.to_N (tAzE l)) = tAzE l) by lia.
  destruct (level_closed m) as (_ & _ & _ & HAe & HBe & _). cbv zeta in HAe, HBe.
  rewrite EQ in *.
  rewrite Uo_eq in HzA. rewrite Uo_eq, Kt_eq in HU4.
  pose proof (gapB_val m ltac:(apply Z.eqb_eq; rewrite Uo_eq, Kt_eq; exact HU4)) as EgB. fold (aL m) in EgB. fold (gBk m) in EgB.
  rewrite lin3s2_train.pw2_eq in HzB2.
  assert (HzB : 0 <= gapB m) by (rewrite EgB; unfold gBk, aL; lia).
  assert (HzB2' : gapB m <= 2 ^ muZ (pk (S m))) by (rewrite EgB; exact HzB2).
  assert (HmR0 : 0 <= mRE p c kk gA gB /\ affL p c kk (gA - cUA c) (gB - cUB c) = true).
  { pose proof HC0 as H0. unfold evC in H0. do 13 (apply andb_prop in H0 as [H0 ?]).
    split; [|assumption]. match goal with Hx : (0 <=? mRE _ _ _ _ _) = true |- _ => apply Z.leb_le in Hx; exact Hx end. }
  destruct HmR0 as [HmR0 Haff].
  pose proof (MB O) as MB0'.
  set (KAc := map N.to_nat (lTkA l)) in *. set (KBc := map N.to_nat (lTkB l)) in *.
  set (K1 := K1Z p c kk gA gB ++ KAc).
  assert (PI : forall t e, evT p c kk gA gB w t = true -> roomE p c kk gA gB t = true ->
                 15 * Z.of_N t - tpE15 p c kk gA gB = 15 * e -> PreI K1 (pk (S m)) (Z.to_N (tAzE l)) t e).
  { intros t e HT HR HL G X HX.
    destruct (pre_childE p c kk gA gB (lNA l) 0 w KAc KBc HKA HKB MA MB0' t G X HC0 HT HCh HR HX)
      as (sf & nf & gf & HsL & EU & Eg & EN & Rn).
    fold p in EQ. rewrite EQ in HsL, Eg, Rn.
    exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [lia|]. split; [lia|].
    unfold K1. rewrite <- !app_assoc. exact Rn. }
  assert (HK1 : Forall (le 2%nat) K1).
  { unfold K1, K1Z. apply Forall_app. split; [|exact HKA]. cbn [app].
    apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. apply dstk_ge2. }
  assert (LB : 15 * Z.of_N (Z.to_N (tpzE m l)) - tpE15 p c kk gA gB = 15 * eBk (S m)).
  { rewrite Etp, HBe. unfold tpzE, eAz, eBz, aL in *. fold p c gA gB kk. lia. }
  assert (LA' : 15 * Z.of_N (Z.to_N (tAzE l)) - tpE15 p c kk gA gB = 15 * eAk (S m)).
  { rewrite EtA, HAe. unfold eAz, aL in HLk. exact HLk. }
  assert (LBA : Z.of_N (Z.to_N (tpzE m l)) - Z.of_N (Z.to_N (tAzE l)) = eBk (S m) - eAk (S m)) by lia.
  destruct (memo_nextG m K1 (Z.to_N (tpzE m l)) (Z.to_N (tAzE l)) HK1 T3p T3a
              (PI _ _ TB RB LB) (PI _ _ TA RA LA') LBA HzA HzB2') as (GA2 & GB2 & NA1 & NB1 & NB01 & EH).
  assert (ED : map N.to_nat (deb p c gA gB kk) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 kk))).
  { apply (deb_dstk p c gA gB Hp HgA HgB HC). exact Haff. }
  assert (ER : N.to_nat (reTokE l) = (3 + Z.to_nat (mRE p c kk gA gB))%nat) by (unfold reTokE; fold p c gA gB kk; lia).
  assert (EKA : map N.to_nat (nTkAe m l) = KAg K1 (Z.to_N (tpzE m l))).
  { unfold nTkAe, KAg, K1, K1Z. fold p c gA gB kk. rewrite !map_app, ED. cbn [map app]. rewrite ER. reflexivity. }
  assert (EKB : map N.to_nat (nTkBe m l) = KBg m K1 (Z.to_N (tAzE l))).
  { unfold nTkBe, KBg, K1, K1Z. fold p c gA gB kk. rewrite !map_app, ED. cbn [map app]. rewrite ER.
    pose proof (tokB1_val m) as ET. replace (N.to_nat (Z.to_N (tokB1Z m))) with (tokB1 m) by (clear - ET T3a T3p;lia). reflexivity. }
  assert (EP : (4 * p + 10 = pk (S m) - 1)%nat) by lia.
  split.
  - unfold lvSt, nextE, MemoSt. cbn [lp lc lgA lgB lNA lTkA lTkB lgSB]. fold p c gA gB.
    rewrite EKA, EKB, EP, EQ, Uo_eq.
    replace (Z.to_nat (gBk m)) with (gBn' m) by (unfold gBn'; rewrite EgB; reflexivity).
    change (Z.to_nat (Uout (pk (S m)) + zAk m)) with (gAn' m).
    split; [exact GA2|]. split; [exact GB2|]. split; [apply NA1|]. split; [intro NBx; apply NB1|].
    intros NB0 HN0. apply NB01.
    rewrite lin3s2_train.pw2_eq in HN0. unfold aL in HN0. clear - EH EQ HN0 Hp T3a T3p p;lia.
  - unfold NumL, nextE. cbn [lp lc lgA lgB]. fold p.
    split; [(clear - EQ Hp T3a T3p p;lia)|]. split; [rewrite EQ, Uo_eq; exact HzA|]. split; [unfold gBk, aL; lia | apply cstF_ok].
Qed.
Definition LCIE (l : Lv) : bool :=
  LkE (lp l) (lc l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) =? 54 * Z.of_nat (lp l) + 21 + 6 * cUB (lc l).
Lemma evenC_facts m w l : evenC m w l = true ->
  evC (lp l) (lc l) (kOf l) (lgA l) (lgB l) (lNA l) 0 = true /\
  15 * (tAzE l - 6) = N15E (lp l) (lc l) (kOf l) (lgA l) (lgB l) /\ (4 * lp l + 11 = pk (S m))%nat.
Proof.
  intro HB. unfold evenC in HB. do 10 (apply andb_prop in HB as [HB ?]). split; [assumption|]. split.
  - match goal with Hx : (15 * (tAzE l - 6) =? _) = true |- _ => apply Z.eqb_eq in Hx; exact Hx end.
  - apply Nat.eqb_eq in HB. exact HB.
Qed.
Lemma lock_arith (tA T0 NN LK a UA UB gA gB zp : Z) :
  NN - T0 = 5 * (LK + 6 * (4 * (gA - UA) + (gB - UB))) -> 15 * (tA - 6) = NN -> LK = 54 * zp + 21 + 6 * UB ->
  zp = 46 * a + 12 -> gA - UA = -266 - 538 * a -> gB = 834 + 1382 * a ->
  15 * tA - T0 = 15 * (-53 - 178 * (4 * a + 1)).
Proof. intros. lia. Qed.
Lemma LCIE_ok l : LCIE l = true ->
  LkE (lp l) (lc l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) = 54 * Z.of_nat (lp l) + 21 + 6 * cUB (lc l).
Proof. unfold LCIE. intro HL. apply Z.eqb_eq. exact HL. Qed.
Theorem lock_from_LCIE m0 w l : NumL l -> LockedL m0 l -> evenC (S m0) w l = true -> LCIE l = true -> lockEB (S m0) l = true.
Proof.
  intros (Hp & HgA & HgB & HC) (Ep & EgB & EgA) HB HL.
  destruct (evenC_facts _ _ _ HB) as (HC0 & LN & _).
  destruct (evC_facts _ _ _ _ _ _ _ HC0) as (Hp3 & Hk2 & _ & _ & _ & HLf & _ & F1 & F2 & F3 & F4 & F5).
  pose proof (affL_ok (lp l) (lc l) (lgA l) (lgB l) Hp (kOf l) O HLf (kOf l - 1)%nat ltac:(lia)) as HA.
  destruct (affOK_ok (lp l) (lc l) (lgA l) (lgB l) (kOf l - 1)%nat HA) as ((_ & _ & _ & HG) & _).
  replace (S (kOf l - 1)) with (kOf l) in HG by lia.
  pose proof (lock_algE (lp l) (lc l) (kOf l) (lgA l) (lgB l) ltac:(lia) ltac:(lia) F1 F2 F5 F3 F4) as EA.
  pose proof (LCIE_ok l HL) as HL'.
  apply lockEB_ok. unfold eAz. rewrite aL_S.
  assert (Epz : Z.of_nat (lp l) = 46 * aL m0 + 12) by (cbn [pk] in Ep; unfold aL; lia).
  exact (lock_arith _ _ _ _ _ _ _ _ _ _ EA LN HL' Epz EgA EgB).
Qed.
Theorem stepEL m0 w l : lvSt l -> NumL l -> LockedL m0 l -> evenC (S m0) w l = true -> LCIE l = true ->
  lvSt (nextE (S m0) l) /\ NumL (nextE (S m0) l) /\ LockedL (S m0) (nextE (S m0) l).
Proof.
  intros HS HN HLk HB HL.
  pose proof (lock_from_LCIE m0 w l HN HLk HB HL) as HLo.
  destruct (stepE0 (S m0) w l HS HN HB HLo) as [S1 N1].
  split; [exact S1|]. split; [exact N1|].
  unfold evenC in HB. do 10 (apply andb_prop in HB as [HB ?]). apply Nat.eqb_eq in HB.
  change (S (4 * lp l + 10) = pk (S (S m0)) /\ gBk (S m0) = gBk (S m0) /\
          lin3s9_uo.UoQ (4 * lp l + 11) + zAk (S m0) - lin3s9_uo.UoQ (S (4 * lp l + 10)) = zAk (S m0)).
  split; [lia|]. split; [reflexivity|].
  replace (S (4 * lp l + 10)) with (4 * lp l + 11)%nat by lia. lia.
Qed.
End lin3e70_step.

Module lin3e25_memo2.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret.
Local Open Scope N_scope.
Definition pE : nat := 242.
Definition TkA : list N := [2; 0x177777777777777777777777777777777777777777777777777777777776a5204cccccccccccccccccccccccccc25b8111111111111111111111111132a; 2; 0x20716666666666666666666666666a6; 2; 0x20071666666666666666666666666a6; 2; 0x20007166666666666666666666666a6; 2; 0x20000716666666666666666666666a6; 2; 0x20000071666666666666666666666a6; 2; 0x20000007166666666666666666666a6; 2; 0x20000000716666666666666666666a6; 2; 0x20000000071666666666666666666a6; 2; 0x20000000007166666666666666666a6; 2; 0x20000000000716666666666666666a6; 2; 0x20000000000071666666666666666a6; 2; 0x20000000000007166666666666666a6; 2; 0x20000000000000716666666666666a6; 2; 0x20000000000000071666666666666a6; 2; 0x20000000000000007166666666666a6; 2; 0x20000000000000000716666666666a6; 2; 0x20000000000000000071666666666a6; 2; 0x20000000000000000007166666666a6; 2; 0x20000000000000000000716666666a6; 2; 0x20000000000000000000071666666a6; 2; 0x20000000000000000000007166666a6; 2; 0x20000000000000000000000716666a6; 2; 0x20000000000000000000000071666a6; 2; 0x20000000000000000000000007166a6; 2; 0x20000000000000000000000000716a6; 2; 0x20000000000000000000000000071a6; 2; 0x2000000000000000000000000000756; 2; 0x1777777777777744c4cccca501111aa].
Definition TkB : list N := [2; 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaba; 2; 0x177777777777777777777777777777777777777777777777777777777776a5204cccccccccccccccccccccccccc25b81111111111111111111111111093; 2; 0x20716666666666666666666666666a6; 2; 0x20071666666666666666666666666a6; 2; 0x20007166666666666666666666666a6; 2; 0x20000716666666666666666666666a6; 2; 0x20000071666666666666666666666a6; 2; 0x20000007166666666666666666666a6; 2; 0x20000000716666666666666666666a6; 2; 0x20000000071666666666666666666a6; 2; 0x20000000007166666666666666666a6; 2; 0x20000000000716666666666666666a6; 2; 0x20000000000071666666666666666a6; 2; 0x20000000000007166666666666666a6; 2; 0x20000000000000716666666666666a6; 2; 0x20000000000000071666666666666a6; 2; 0x20000000000000007166666666666a6; 2; 0x20000000000000000716666666666a6; 2; 0x20000000000000000071666666666a6; 2; 0x20000000000000000007166666666a6; 2; 0x20000000000000000000716666666a6; 2; 0x20000000000000000000071666666a6; 2; 0x20000000000000000000007166666a6; 2; 0x20000000000000000000000716666a6; 2; 0x20000000000000000000000071666a6; 2; 0x20000000000000000000000007166a6; 2; 0x20000000000000000000000000716a6; 2; 0x20000000000000000000000000071a6; 2; 0x2000000000000000000000000000756; 2; 0x1777777777777744c4cccca501111aa].
Definition gSB : N := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a14.
Definition gSA : N := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe.
Definition LA1 : list run := [(S0, 2); (S1, 2); (S0, 1); (S1, 2); (S0, 1); (S1, 0x177777777777777777777777777777777777777777777777777777777776a5204cccccccccccccccccccccccccc25b8111111111111111111111111132a); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20716666666666666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20071666666666666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20007166666666666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000716666666666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000071666666666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000007166666666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000716666666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000071666666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000007166666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000716666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000071666666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000007166666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000716666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000071666666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000007166666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000716666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000071666666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000007166666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000000716666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000000071666666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000000007166666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000000000716666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000000000071666a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000000000007166a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000000000000716a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20000000000000000000000000071a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x2000000000000000000000000000756); (S0, 1); (S1, 2); (S0, 1); (S1, 0x1777777777777744c4cccca501111aa); (S0, 1); (S1, 2); (S0, 1); (S1, 0x22966676); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20296676); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20029676); (S0, 1); (S1, 2); (S0, 1); (S1, 0x20002976); (S0, 1); (S1, 2); (S0, 1); (S1, 0x200002a6); (S0, 1); (S1, 2); (S0, 1); (S1, 0x1ec43164)].
Definition WA1r : list run := [(S0, 3); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 0xf); (S0, 1); (S1, 3); (S0, 1); (S1, 3); (S0, 1); (S1, 6); (S0, 2); (S1, 7)].
Definition DgA : list nat := lin3e1b_fastphi2.phiONW2 (S pE) (2 * lin3e0_fastphi.LpF (S pE) - 2).
Lemma memA_ok : lin3s2_train.memOK (S pE) DgA = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma splitA : left_split LA1 = Some (2, stackN TkA ++ KAR).
Proof. vm_cast_no_check (eq_refl (Some (2, stackN TkA ++ KAR))). Qed.
Lemma stripA T : strip (rle_cells (S0 :: flat (enc DgA) ++ tc t1)) (WA1r ++ T) = Some T.
Proof. exact_no_check (eq_refl (Some T)). Qed.
End lin3e25_memo2.

Module lin3e56_k3.
Import lin3e23_val2 lin3e56_memo.
Module M := lin3e25_memo2.
Definition lv3 : Lv := mkLv 242 c_e2 gA_e2 gB_e2 NA_e2 M.TkA M.TkB M.gSB M.gSA 34 30.
End lin3e56_k3.

Module lin3e63_inst.
Import Individual62 lin3e23_seq lin3e56_memo lin3e56_k3 lin3e63_step List NArith ZArith Bool Lia ListNotations.
Fixpoint lNeqb (a b : list N) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => N.eqb x y && lNeqb a' b' | _, _ => false end.
Lemma lNeqb_eq a : forall b, lNeqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; try discriminate; [reflexivity|].
  cbn [lNeqb] in H. apply andb_prop in H as [H1 H2]. apply N.eqb_eq in H1. rewrite H1, (IH b H2). reflexivity.
Qed.
Definition cEqb (a b : cst) : bool :=
  (cUA a =? cUA b)%Z && (cUB a =? cUB b)%Z && (cCA a =? cCA b)%Z && (cCB a =? cCB b)%Z && (cTA a =? cTA b)%Z &&
  (cTB a =? cTB b)%Z && (cKd a =? cKd b)%Z.
Lemma cEqb_eq a b : cEqb a b = true -> a = b.
Proof.
  destruct a, b. unfold cEqb. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end. subst. reflexivity.
Qed.
Definition lvEqb (a b : Lv) : bool :=
  Nat.eqb (lp a) (lp b) && cEqb (lc a) (lc b) && (lgA a =? lgA b)%Z && (lgB a =? lgB b)%Z && (lNA a =? lNA b)%Z &&
  lNeqb (lTkA a) (lTkA b) && lNeqb (lTkB a) (lTkB b) && N.eqb (lgSB a) (lgSB b) && N.eqb (lgSA a) (lgSA b) &&
  Nat.eqb (lnB a) (lnB b) && Nat.eqb (lnA a) (lnA b).
Lemma lvEqb_eq a b : lvEqb a b = true -> a = b.
Proof.
  destruct a, b. unfold lvEqb. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : cEqb _ _ = true |- _ => apply cEqb_eq in H
  | H : lNeqb _ _ = true |- _ => apply lNeqb_eq in H
  end. subst. reflexivity.
Qed.
Definition tp2 : N := nth 57 lin3e25_memo2.TkA 0%N.
Definition gA2 : Z := (cUA (cstF 58) - 804)%Z.
Definition gB2 : Z := 2216%Z.
Definition NA2 : Z := (WB 58 - 2)%Z.
Definition gSB2 : N := Z.to_N (WA 58 - cCA (cstF 58) - 3 * zA 58 (cstF 58) gA2 gB2 0).
Definition TkB2 : list N := [2%N; Z.to_N (Z.of_N gSB2 - gB2 - 50); 2%N; Z.to_N (Z.of_N tp2 - 183)].
Definition lv2 : Lv := mkLv 58 (cstF 58) gA2 gB2 NA2 [2%N; tp2] TkB2 gSB2 (Z.to_N NA2) 13 8.
Definition scB2 : list (N * nat) := [(10, 3%nat); (11, 1%nat); (1, 4%nat); (19, 1%nat); (1, 1175%nat)]%N.
Definition scA2 : list (N * nat) := [(10, 3%nat); (11, 1%nat); (1, 1211%nat)]%N.
Lemma chk2 : lvChk scB2 scA2 64 [] lv2 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma gSA2 : Z.of_N (lgSA lv2) = lNA lv2.
Proof. vm_compute. reflexivity. Qed.
Theorem st2 : lvSt lv2 /\ SideL lv2.
Proof. exact (base scB2 scA2 64 lv2 chk2 gSA2). Qed.
Definition tp3 : N := nth 1 lin3e25_memo2.TkA 0%N.
Definition par23 : Par := mkPar tp3 34 30.
Definition sc23 : list (N * nat) := map (fun j => (j, 1%nat)) [100; 13; 8; 0; 100; 13; 9; 4; 0; 100; 13; 8; 0; 100; 13; 9; 3; 1]%N.
Definition scB3 : list (N * nat) := sc23 ++ [(19, 1%nat); (1, 4445%nat)]%N.
Definition scA3 : list (N * nat) := sc23 ++ [(1, 4516%nat)]%N.
Lemma chk23 : lvChk scB3 scA3 64 (lvTab lv2) (nextLv par23 lv2) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem st3t : lvSt (nextLv par23 lv2) /\ SideL (nextLv par23 lv2).
Proof. exact (step scB3 scA3 64 par23 lv2 (proj1 st2) (proj2 st2) chk23). Qed.
Lemma eqb23 : lvEqb (nextLv par23 lv2) lv3 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem st3_2 : lvSt lv3 /\ SideL lv3.
Proof. rewrite <- (lvEqb_eq _ _ eqb23). exact st3t. Qed.
End lin3e63_inst.

Module lin3e67_inst.
Import lin3e23_seq lin3e56_memo lin3e56_k3 lin3e56_k4 lin3e63_step lin3e63_inst lin3e65_const lin3e67_step lin3e67_lock.
Local Open Scope Z_scope.
Definition stEqb (a b : Lv) : bool :=
  Nat.eqb (lp a) (lp b) && (lgA a =? lgA b) && (lgB a =? lgB b) && (lNA a =? lNA b) &&
  lNeqb (lTkA a) (lTkA b) && lNeqb (lTkB a) (lTkB b) && N.eqb (lgSB a) (lgSB b).
Lemma stEqb_st a b : stEqb a b = true -> lvSt a -> lvSt b.
Proof.
  destruct a, b. unfold stEqb, lvSt. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : lNeqb _ _ = true |- _ => apply lNeqb_eq in H
  end. subst. exact (fun x => x).
Qed.
Lemma side_num l : SideL l -> NumL l.
Proof. intros ((H1 & H2 & H3 & H4 & _) & _). repeat split; assumption. Qed.
Lemma eq34o : stEqb (nextO 2 lv3) lv4 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition lockedB (m0 : nat) (l : Lv) : bool :=
  Nat.eqb (S (lp l)) (lin3d16_seeds.pk (S m0)) && (lgB l =? gBk m0) && (lgA l - cUA (lc l) =? zAk m0).
Lemma lockedB_ok m0 l : lockedB m0 l = true -> LockedL m0 l.
Proof.
  unfold lockedB, LockedL. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. auto.
Qed.
Lemma locked3 : LockedL 1 lv3. Proof. apply lockedB_ok. vm_cast_no_check (eq_refl true). Qed.
Lemma locked4 : LockedL 2 lv4. Proof. apply lockedB_ok. vm_cast_no_check (eq_refl true). Qed.
End lin3e67_inst.

Module perf04_num.
Import Individual62 lin3e56_k4 lin3e67_step.
Lemma num4 : NumL lv4.
Proof. split; [apply Nat.leb_le | split; [apply Z.leb_le | split; [apply Z.leb_le|]]]; vm_cast_no_check (eq_refl true). Qed.
End perf04_num.

Module lin3e69_inst.
Import lin3e23_seq lin3e56_memo lin3e56_k3 lin3e56_k4 lin3e63_step lin3e67_inst lin3e69_seq.
Local Open Scope Z_scope.
Lemma na3 : lNA lv3 <= WB (lp lv3).
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma kOf4 : kOf lv4 = 486%nat.
Proof. rewrite (kOf_val 2 lv4 ltac:(lia) perf04_num.num4 locked4). reflexivity. Qed.
End lin3e69_inst.

Module lin3e69_step.
Import lin3b1_jump lin3e16_child lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first lin3e29_chain lin3e29_m3 lin3e31_cert lin3e56_memo
 lin3e63_step lin3e65_const lin3e65_child lin3e65_tp lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop
 lin3e69_size lin3e35_kap lin3e35_cst.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation G := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation T := (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)))).
Local Notation Sv := (EvES (lp l) (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))) + 2)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation F := (FF (2 * lp l + 4)).
Lemma F_Q : F = 4096 * Q /\ 3 * LN_ (2 * p + 4) + 1 = 1024 * Q.
Proof.
  split.
  - unfold FF. replace (Z.of_nat (2 * p + 4 + 2)) with (2 * Z.of_nat p + 6) by lia.
    rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (4 ^ 2) with 16. change (4 ^ 6) with 4096. ring.
  - pose proof (lin3e17_law.LpN_Z (2 * p + 4)) as E. unfold LN_.
    replace (Z.of_nat (S (2 * p + 4))) with (2 * Z.of_nat p + 5) in E by lia.
    rewrite Z.pow_add_r, Z.pow_mul_r in E by lia. change (4 ^ 2) with 16 in E. change (4 ^ 5) with 1024 in E. lia.
Qed.
Lemma N15_lb : 15 * (F * F) <= N15f p c K gA gB kk.
Proof.
  destruct F_Q as [EF _]. destruct (Q_bd m0 l Hm HN HL) as (Q0 & Q1 & _). pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am. destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  unfold N15f, UcR. rewrite (Yg_val m0 l Hm HN HL), EFb, Z.pow_2_r.
  pose proof (ucr_lb (Z.of_nat (2 * p + 4) + 3) F ltac:(lia) ltac:(lia) ltac:(lia)) as HU.
  assert (HY : 0 <= F * (288 * a + 98)) by (apply Z.mul_nonneg_nonneg; lia).
  replace (30 * F * (80 * a + 28 - 8 * Z.of_nat p - 30)) with (- 30 * (F * (288 * a + 98))) by (rewrite Pa; ring).
  pose proof (N2Z.is_nonneg (cwF K)). pose proof (N2Z.is_nonneg G). pose proof (N2Z.is_nonneg (absQ (6 * LpN p - 4) (dtsN p))).
  set (x1 := Z.of_N (cwF K)) in *. set (x2 := Z.of_N G) in *. set (x3 := Z.of_N (absQ (6 * LpN p - 4) (dtsN p))) in *.
  set (FF2 := F * F) in *. set (y := F * (288 * a + 98)) in *. set (ss := Sv) in *. set (u := 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1)) in *.
  set (f := F) in *. set (qq := Q) in *. clearbody x1 x2 x3 FF2 y ss u f qq. lia.
Qed.
Lemma tA_lb : F * F + 6 <= tAz l.
Proof. pose proof N15_lb as H. unfold tAz. set (n := N15f p c K gA gB kk) in *. set (FF2 := F * F) in *. clearbody n FF2. lia. Qed.
Lemma life_bd : 0 <= lifeSZ p K G /\ lifeSZ p K G <= Sv + 10 * Z.of_nat p + 26.
Proof.
  destruct (Sv_bd m0 l Hm HN HL) as [S0 _]. destruct (Q_bd m0 l Hm HN HL) as (_ & Q1 & _). pose proof (lev_am m0 l Hm HN HL) as Am.
  unfold lifeSZ. replace (2 * p + 5)%nat with (S (2 * p + 4)) by lia. rewrite cells0_k.
  pose proof (kapG_le 1 (2 * p + 4)) as H1. unfold k1.
  set (x := kapG 1 (2 * p + 4)) in *. set (ss := Sv) in *. set (qq := Q) in *. clearbody x ss qq. lia.
Qed.
Lemma Fb1_val t : F * F + 6 <= t ->
  Z.of_N (FbE p c gA gB kk (t - 2)) = t + T - 32 * L - 80 * a - 38 /\
  lifeSZ p K G + 8 * LN_ (2 * p + 4) + 4200 <= t + T - 32 * L - 80 * a - 38.
Proof.
  intro Ht. destruct (levC m0 l Hm HN HL) as (_ & _ & _ & _ & _ & _ & EKd & _).
  destruct F_Q as [EF EL2]. destruct (Q_bd m0 l Hm HN HL) as (Q0 & Q1 & _). pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am. destruct (T_bd m0 l Hm HN HL) as [T0 _]. destruct (Sv_bd m0 l Hm HN HL) as [_ S1].
  destruct life_bd as [_ LB]. pose proof (sq_lb F Q EF ltac:(lia)) as HF2.
  unfold FbE. rewrite (eEnd_val m0 l Hm HN HL), EKd.
  set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *.
  clearbody FF2 ss qq tt lf L2. split; lia.
Qed.
Section Odd.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HNA : lNA l <= WB p.
Lemma pref_ok t : F * F + 6 <= t ->
  prefB p c K gA gB (lNA l) 0 kk (m0 + 5) (m0 + 5) (m0 + 6) (Z.to_N t) = true /\ roomZ l t = true.
Proof.
  intro Ht. destruct (Fb1_val t Ht) as [EFb HFb].
  destruct (levC m0 l Hm HN HL) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct F_Q as [EF EL2]. destruct (Q_bd m0 l Hm HN HL) as (Q0 & Q1 & _). pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am. destruct (T_bd m0 l Hm HN HL) as [T0 T1]. destruct (Sv_bd m0 l Hm HN HL) as [S0 S1].
  destruct life_bd as [LB0 LB]. pose proof (sq_lb F Q EF ltac:(lia)) as HF2. pose proof (lev_Lp m0 l Hm HN HL) as Lp16.
  destruct (z_closed m0 l Hm HN HL 0) as [A0 B0]. destruct (z_closed m0 l Hm HN HL 1) as [A1 _].
  change (16 ^ Z.of_nat 0) with 1 in A0. change (16 ^ Z.of_nat 1) with 16 in A1.
  assert (Et : Z.of_N (Z.to_N t) = t) by (set (FF2 := F * F) in *; clearbody FF2; lia).
  pose proof (lin3m2_ahalf.cOv_spec (2 * p + 5)) as [HO _]. rewrite <- lin3m3_ovf.cOvN_eq in HO.
  destruct (stats m0 p (lev_p m0 l Hm HN HL)) as (_ & _ & _ & _ & _ & Edb).
  pose proof (U16c_k (2 * p + 4) ltac:(lia)) as EU. pose proof (N2Z.is_nonneg (kapG 3 (2 * p + 4))) as K3. unfold k3 in EU.
  assert (HS : lin3e29_chain.stopB p (m0 + 5) (m0 + 5) (m0 + 6) K G (FbE p c gA gB kk (Z.of_N (Z.to_N t) - 2)) = true).
  { apply (stopB_odd m0 l Hm HN HL _ Ho). rewrite Et. apply N2Z.inj_le. rewrite EFb. change (Z.of_N 4100) with 4100.
    set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *. unfold LN_ in *. clearbody lf. lia. }
  split.
  - unfold prefB. cbv zeta. fold G. rewrite HS. unfold roomB, endB. rewrite Et, !(eEnd_val m0 l Hm HN HL), (aSZ_val m0 l Hm HN HL), EFb, EUB, EKd, EWA, EWB, ECA, ECB.
    set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *.
    set (za0 := zA p c gA gB 0) in *. set (zb0 := zB p c gA gB 0) in *. set (za1 := zA p c gA gB 1) in *.
    set (ov := lin3m3_ovf.cOvN (2 * p + 5)) in *. set (na := lNA l) in *.
    clearbody FF2 ss qq tt lf L2 za0 zb0 za1 ov na. clear HS.
    rewrite andb_true_r. repeat (apply andb_true_intro; split); first [apply N.leb_le | apply Z.leb_le]; (clear - A0 A1 Am B0 EFb EL2 EWB Et HFb HNA HO Hm LB LB0 Lp16 Pa Q1 S0 S1 T0 T1;lia).
  - unfold roomZ, gSZ. rewrite EFb, Edb, EU.
    set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *.
    set (x3 := Z.of_N (kapG 3 (2 * p + 4))) in *. set (ov := lin3m3_ovf.cOvN (2 * p + 5)) in *. unfold LN_ in *. set (L2 := Z.of_N (LpN (2 * p + 4))) in *.
    clearbody FF2 ss qq tt lf L2 x3 ov. clear HS.
    apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.
End Odd.
End Real.
#[local] Unset Default Proof Using.
Lemma and16 (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true -> b10 = true ->
  b11 = true -> b12 = true -> b13 = true -> b14 = true -> b15 = true -> b16 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13 && b14 && b15 && b16 = true.
Proof. intros. subst. reflexivity. Qed.
Theorem stepO_real m0 l kr k0c j h1 r1 k2 : (1 <= m0)%nat -> Nat.odd m0 = true ->
  lvSt l -> NumL l -> LockedL m0 l -> lNA l <= WB (lp l) ->
  certF2B (2 * lp l + 4) (Z.to_N (80 * aL m0 + 28)) kr k0c j h1 r1 k2 = true ->
  lvSt (nextO (S m0) l) /\ NumL (nextO (S m0) l) /\ LockedL (S m0) (nextO (S m0) l).
Proof.
  intros Hm Ho HS HN HL HNA HC.
  apply (stepL_all m0 (mkW (m0 + 5) (m0 + 5) (m0 + 6) (m0 + 5) (m0 + 5) (m0 + 6) kr k0c j h1 r1 k2) l HS HN HL).
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  assert (Htp : FF (2 * lp l + 4) * FF (2 * lp l + 4) + 6 <= tpz (S m0) l).
  { unfold tpz, eBz, eAz, aL. set (x := FF (2 * lp l + 4) * FF (2 * lp l + 4)) in *. clearbody x. lia. }
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ Htp) as [P1 R1]. destruct (pref_ok m0 l Hm HN HL Ho HNA _ HtA) as [P2 R2].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  assert (H4100 : (4100 <= Fb2L (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l) (Nat.pred (kOf l)))%N) by lia.
  pose proof (stopB_odd m0 l Hm HN HL _ Ho H4100) as S2.
  pose proof (Yg_val m0 l Hm HN HL) as EY.
  unfold oddC. cbn [wk0 wjw1 wjw wj0 wj1 wj2 wkr wk0c wj wh1 wr1 wk2].
  apply and16.
  - apply Nat.eqb_eq. exact (Qn_pk m0 (lp l) Ep).
  - apply Nat.leb_le. exact (kOf_ge2 m0 l Hm HN HL).
  - apply kOK_KfL. destruct HN as (Hp & _). exact Hp.
  - exact P1.
  - exact P2.
  - exact S2.
  - apply debB_lv.
  - apply Z.leb_le. rewrite EY. unfold aL. lia.
  - apply N.leb_le. lia.
  - rewrite EY. exact HC.
  - exact R1.
  - exact R2.
  - apply LN_all.
  - exact (lvU m0 (lp l) Ep).
  - exact (lvK m0 (lp l) Ep).
  - exact (lvG m0 (lp l) Ep).
Qed.
Lemma next_NA m l : lNA (nextO m l) <= WB (lp (nextO m l)).
Proof. unfold nextO. cbn [lNA lp]. lia. Qed.
End lin3e69_step.

Module lin3e71_step.
Import lin3b1_jump lin3d16_seeds lin3e23_seq lin3e31_cert lin3e56_memo lin3e56_k3 lin3e56_k4 lin3e63_inst lin3e65_const lin3e67_step lin3e67_lock
 lin3e67_inst lin3e69_step lin3e69_inst lin3e68_cert lin3e71_cert.
Local Open Scope Z_scope.
Lemma Pn_lv m0 p : S p = pk (S m0) -> (2 * p + 4)%nat = PnW m0.
Proof. cbn [pk]. unfold PnW. lia. Qed.
Lemma Yg_lv m0 : Z.to_N (80 * aL m0 + 28) = YgW m0.
Proof. unfold YgW, aL. rewrite LpN_eq. lia. Qed.
Theorem certW_lv m0 p Yz : S p = pk (S m0) -> Yz = 80 * aL m0 + 28 ->
  certWB (2 * p + 4) (Z.to_N Yz) (qW m0) (qW m0) (sW m0) (a1W m0) (qW m0) 1 (jW m0) (jW m0) = true.
Proof. intros E ->. rewrite (Pn_lv m0 p E), Yg_lv. apply certW_all. Qed.
Theorem certW_real m0 l : LockedL m0 l ->
  certWB (2 * lp l + 4) (Z.to_N (80 * aL m0 + 28)) (qW m0) (qW m0) (sW m0) (a1W m0) (qW m0) 1 (jW m0) (jW m0) = true.
Proof. intros (E & _). exact (certW_lv m0 (lp l) _ E eq_refl). Qed.
Theorem certF2_real m0 l : LockedL m0 l ->
  certF2B (2 * lp l + 4) (Z.to_N (80 * aL m0 + 28)) (krw (Z.to_N (80 * aL m0 + 28)) (qW m0) (qW m0) (sW m0)) (jW m0) (jW m0) 0
    (r1W (2 * lp l + 4) (a1W m0)) (k2w (a1W m0) 1) = true.
Proof. intro HL. exact (certW_F2B _ _ _ _ _ _ _ _ _ _ (certW_real m0 l HL)). Qed.
Theorem stepO_all m0 l : (1 <= m0)%nat -> Nat.odd m0 = true ->
  lvSt l -> NumL l -> LockedL m0 l -> lNA l <= WB (lp l) ->
  lvSt (nextO (S m0) l) /\ NumL (nextO (S m0) l) /\ LockedL (S m0) (nextO (S m0) l).
Proof.
  intros Hm Ho HS HN HL HNA.
  exact (stepO_real m0 l _ _ _ _ _ _ Hm Ho HS HN HL HNA (certF2_real m0 l HL)).
Qed.
Theorem base3 : lvSt lv3 /\ NumL lv3 /\ LockedL 1 lv3 /\ lNA lv3 <= WB (lp lv3).
Proof.
  split; [exact (proj1 st3_2)|]. split; [exact (side_num lv3 (proj2 st3_2))|]. split; [exact locked3 | exact na3].
Qed.
Theorem st4A : lvSt (nextO 2 lv3) /\ NumL (nextO 2 lv3) /\ LockedL 2 (nextO 2 lv3).
Proof.
  destruct base3 as (HS & HN & HL & HNA). exact (stepO_all 1 lv3 ltac:(lia) eq_refl HS HN HL HNA).
Qed.
Theorem lvSt4A : lvSt lv4.
Proof. exact (stEqb_st _ _ eq34o (proj1 st4A)). Qed.
Definition RealL (m0 : nat) (l : Lv) : Prop := lvSt l /\ NumL l /\ LockedL m0 l /\ lNA l <= WB (lp l).
Theorem stepO_inv m0 l : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l -> RealL (S m0) (nextO (S m0) l).
Proof.
  intros Hm Ho (HS & HN & HL & HNA). destruct (stepO_all m0 l Hm Ho HS HN HL HNA) as (S' & N' & L').
  split; [exact S'|]. split; [exact N'|]. split; [exact L' | apply next_NA].
Qed.
Theorem real3 : RealL 1 lv3.
Proof. exact base3. Qed.
Lemma na4 : lNA lv4 <= WB (lp lv4).
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Theorem real4r : RealL 2 lv4.
Proof. split; [exact lvSt4A|]. split; [exact perf04_num.num4|]. split; [exact locked4 | exact na4]. Qed.
End lin3e71_step.

Module lin3e70_two.
Import lin3e23_seq lin3e56_memo lin3e67_step lin3e67_lock lin3e70_step.
Local Open Scope Z_scope.
Definition Real (m0 : nat) (l : Lv) : Prop := lvSt l /\ NumL l /\ LockedL m0 l /\ lNA l <= WB (lp l).
Lemma next_NAE m l : lNA (nextE m l) <= WB (lp (nextE m l)).
Proof. unfold nextE. cbn [lNA lp]. lia. Qed.
Theorem stepE_R m0 w l : Real m0 l -> evenC (S m0) w l = true -> LCIE l = true -> Real (S m0) (nextE (S m0) l).
Proof.
  intros (HS & HN & HL & _) HB HI.
  destruct (stepEL m0 w l HS HN HL HB HI) as (S1 & N1 & L1).
  split; [exact S1|]. split; [exact N1|]. split; [exact L1 | apply next_NAE].
Qed.
End lin3e70_two.

Module lin3e70_real.
Import lin3e56_memo lin3e63_step lin3e65_child lin3e69_easy lin3e69_size lin3d16_seeds lin3e70_child lin3e70_chk lin3e70_step lin3e70_two.
Local Open Scope Z_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx lin3e35_kap.P0K lin3e9_inv.mZ.
Theorem N15E_div p c k gA gB : exists w, N15E p c k gA gB = 15 * w.
Proof.
  unfold N15E, UcR. replace (2 * p + 4)%nat with (2 * (p + 2))%nat by lia. rewrite FF_16.
  destruct (pow16_15 (p + 2 + 1)) as [q [_ E]]. rewrite E.
  set (Y := YzL p c k gA gB - 8 * Z.of_nat p - 30). set (A := cntE (S (S p)) p (G2E p c k gA gB)).
  set (B := Z.of_N (FbT p c k gA gB (hbE p c k gA gB)) - 4). set (P := Z.of_nat (2 * (p + 2))).
  exists (22 * (15 * q * q + 2 * q) - 8 * (P + 3) * (15 * q + 1 + 1) - 2 * (15 * q + 1) * Y + A + B + 10 * q + 20 * Z.of_nat p + 73).
  clearbody Y A B P. ring.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx lin3e35_kap.P0K lin3e9_inv.mZ.
Lemma LN_allE l : (15 * (tAzE l - 6) =? N15E (lp l) (lc l) (kOf l) (lgA l) (lgB l)) = true.
Proof.
  unfold tAzE. destruct (N15E_div (lp l) (lc l) (kOf l) (lgA l) (lgB l)) as [w E]. apply Z.eqb_eq. rewrite E.
  replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia. ring.
Qed.
Definition runE (m : nat) (w : EWit) (l : Lv) : bool :=
  evC (lp l) (lc l) (kOf l) (lgA l) (lgB l) (lNA l) 0 &&
  evT (lp l) (lc l) (kOf l) (lgA l) (lgB l) w (Z.to_N (tpzE m l)) && evT (lp l) (lc l) (kOf l) (lgA l) (lgB l) w (Z.to_N (tAzE l)) &&
  chC (lp l) (lc l) (kOf l) (lgA l) (lgB l) w &&
  roomE (lp l) (lc l) (kOf l) (lgA l) (lgB l) (Z.to_N (tpzE m l)) && roomE (lp l) (lc l) (kOf l) (lgA l) (lgB l) (Z.to_N (tAzE l)).
Lemma evenC_run m0 w l : S (lp l) = pk (S m0) -> runE (S m0) w l = true -> evenC (S m0) w l = true.
Proof.
  intros E H. unfold runE in H. do 5 (apply andb_prop in H as [H ?]).
  unfold evenC.
  rewrite (lvG m0 (lp l) E), (lvU m0 (lp l) E), (LN_allE l), H.
  rewrite (lvK m0 (lp l) E).
  rewrite (proj2 (Nat.eqb_eq _ _) (Qn_pk m0 (lp l) E)).
  repeat match goal with Hx : _ = true |- _ => rewrite Hx; clear Hx end. reflexivity.
Qed.
Theorem stepE_realR m0 w l : Real m0 l -> runE (S m0) w l = true -> LCIE l = true -> Real (S m0) (nextE (S m0) l).
Proof.
  intros HR HB HI. destruct HR as (HS & HN & HL & HNA).
  exact (stepE_R m0 w l (conj HS (conj HN (conj HL HNA))) (evenC_run m0 w l (proj1 HL) HB) HI).
Qed.
End lin3e70_real.

Module lin3e74_cyc.
Import lin3d16_seeds lin3e22_fam lin3e22_chk lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_const lin3e65_lock lin3e67_step lin3e67_lock
 lin3e69_lci lin3e69_seq lin3e69_stop lin3e69_size lin3e22_stop lin3e72_lev.
Local Open Scope Z_scope.
Lemma affL_le p c n : forall m a b, (m <= n)%nat -> affL p c n a b = true -> affL p c m a b = true.
Proof.
  induction n as [|n IH]; intros m a b Hm H.
  - replace m with O by lia. reflexivity.
  - destruct m as [|m]; [reflexivity|]. cbn [affL] in H |- *. cbv zeta in H |- *.
    apply andb_prop in H as [H1 H2]. rewrite H1. cbn [andb]. apply IH; [lia | exact H2].
Qed.
Lemma k1_488 : k1 488 = 488.
Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation zBi := (zB (lp l) (lc l) (lgA l) (lgB l)).
Local Notation xq := (xqN (m0 + 2)).
Local Notation xz := (xZ (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l)).
Local Notation EV := (fun i : nat => EvEK (lp l) (xqN (m0 + 2) i)).
Lemma kap4 : Z.of_N (p4 (m0 + 2)) = 12 * a + 4.
Proof.
  rewrite lin3e29_chain.p4_Z. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  replace (Z.of_nat (m0 + 2)) with (Z.succ (Z.of_nat (S m0))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma xs15 j : 15 * Z.of_N (xs (x0Kap (m0 + 2)) (DKap (m0 + 2)) j) = (828 + 1440 * a) * 16 ^ Z.of_nat j + 960 * a + 312.
Proof.
  pose proof (xs_closed (m0 + 2) j) as E. pose proof kap4 as K4. pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (EW : Z.of_N (16 ^ N.of_nat j) = 16 ^ Z.of_nat j) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (ED : Z.of_N (DKap (m0 + 2)) = 960 * a + 312) by (unfold DKap; lia).
  assert (EC : Z.of_N (cKap (m0 + 2)) = 828 + 1440 * a) by (unfold cKap; lia).
  apply (f_equal Z.of_N) in E. rewrite N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, EW, ED, EC in E.
  change (Z.of_N 15) with 15 in E. rewrite E. ring.
Qed.
Lemma xq15 i : 15 * Z.of_N (xq i) = (13248 + 23040 * a) * 16 ^ Z.of_nat i + 960 * a + 312.
Proof. unfold xqN. rewrite (xs15 (S i)), Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
Lemma ccZ_val : ccZ p c K = - 552 * a - 160.
Proof.
  destruct (EvF_lv m0 l Hm HN HL) as [EE _]. destruct (levC m0 l Hm HN HL) as (EUA & _ & ECA & _ & _ & _ & _ & EWA & _).
  pose proof (lev_L4 m0 l Hm HN HL) as L4. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold ccZ, gdZ. rewrite EE, EUA, ECA, EWA, <- L4. lia.
Qed.
Lemma xz15 i : 15 * xz i = (13248 + 23040 * a) * 16 ^ Z.of_nat i + 960 * a + 312.
Proof.
  rewrite xZ_eq, ccZ_val. destruct (z_closed m0 l Hm HN HL i) as [A1 _].
  set (E := 16 ^ Z.of_nat i) in *. set (za := zAi i) in *.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * (a * E)) in A1 by ring.
  replace ((13248 + 23040 * a) * E) with (13248 * E + 23040 * (a * E)) by ring.
  set (ae := a * E) in *. clearbody E ae za. lia.
Qed.
Theorem orbit i : xz i = Z.of_N (xq i).
Proof. pose proof (xz15 i). pose proof (xq15 i). lia. Qed.
Lemma GZ_val i : GZ p c gA gB i = 6 * L + 4 * zAi i + 414 * a + 114.
Proof.
  destruct (levC m0 l Hm HN HL) as (EUA & _ & ECA & _ & _ & _ & _ & EWA & _).
  pose proof (lev_L4 m0 l Hm HN HL) as L4. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold GZ, eAeZ, gdZ. rewrite EUA, ECA, EWA, <- L4. lia.
Qed.
Lemma k_le : (2 * k + m0 + 3 <= p)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. rewrite (kOf_val m0 l Hm HN HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)) as D2. lia.
Qed.
Lemma pb i : (i < k)%nat -> 1024 * ((3 * a + 1) * 16 ^ Z.of_nat i) <= 3 * L + 1.
Proof.
  intro Hi. pose proof k_le as KL. rewrite (pw_i m0 l Hm HN HL i), (lev_L4 m0 l Hm HN HL).
  change 1024 with (4 ^ 5). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia.
Qed.
Lemma P4_L : 4 * P4 = 3 * L + 1.
Proof. pose proof (lev_L4 m0 l Hm HN HL) as L4. rewrite Nat2Z.inj_succ, Z.pow_succ_r in L4 by lia. lia. Qed.
Lemma P4_big : 1000000 <= P4.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (4 ^ 10 <= P4) by (apply Z.pow_le_mono_r; lia). change (4 ^ 10) with 1048576 in *. lia.
Qed.
Lemma Q_P4 : Q = P4 * P4. Proof. apply pow4_sq. Qed.
Lemma Q_big : 1000000 * P4 <= Q.
Proof. rewrite Q_P4. pose proof P4_big. nia. Qed.
Lemma xz_bd i : (i < k)%nat -> 8000 <= xz i /\ xz i <= 3 * P4 /\ xz (S i) - xz i = (13248 + 23040 * a) * 16 ^ Z.of_nat i.
Proof.
  intro Hi. pose proof (xz15 i) as X1. pose proof (xz15 (S i)) as X2. pose proof (pb i Hi) as PB. pose proof P4_L as PL.
  pose proof P4_big as PG. pose proof (lev_am m0 l Hm HN HL) as Am.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in X2 by lia.
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (E := 16 ^ Z.of_nat i) in *.
  replace ((13248 + 23040 * a) * (16 * E)) with (211968 * E + 368640 * (a * E)) in X2 by ring.
  replace ((13248 + 23040 * a) * E) with (13248 * E + 23040 * (a * E)) in * by ring.
  replace ((3 * a + 1) * E) with (3 * (a * E) + E) in PB by ring.
  assert (AE5 : 5 * E <= a * E) by (apply mul_ge5; lia).
  assert (AE1 : a <= a * E) by (apply mul_ge1; lia).
  set (ae := a * E) in *. set (x := xz i) in *. set (x' := xz (S i)) in *. clearbody E ae x x'. lia.
Qed.
Lemma EV15 i : 15 * EV i = 4096 * Q - 480 * (P4 * xz i) - 76.
Proof.
  cbv beta. change (EvEK p (xq i)) with (EvEOf p (xq i)). rewrite EvEOf_15, N2Z.inj_add, N2Z.inj_mul, lin3e29_chain.p4_Z, <- orbit.
  change (Z.of_N 2) with 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite Q_P4. ring.
Qed.
Lemma EV_bd i : (i < k)%nat -> 177 * Q - 6 <= EV i /\ EV i - EV (S i) = 32 * P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i).
Proof.
  intro Hi. destruct (xz_bd i Hi) as (X0 & X1 & X2). pose proof (EV15 i) as E1. pose proof (EV15 (S i)) as E2.
  pose proof P4_big as PG. pose proof Q_P4 as QP.
  assert (M : 0 <= P4 * xz i /\ P4 * xz i <= P4 * (3 * P4)) by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg_l; lia]).
  cbv beta in *. split.
  - replace (P4 * (3 * P4)) with (3 * Q) in M by (rewrite QP; ring).
    set (xp := P4 * xz i) in *. set (qq := Q) in *. set (ev := EvEK p (xq i)) in *. clearbody xp qq ev. lia.
  - assert (E3 : P4 * xz (S i) = P4 * xz i + P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) by (rewrite <- X2; ring).
    rewrite E3 in E2. replace (32 * P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) with (32 * (P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i))) by ring.
    set (xp := P4 * xz i) in *. set (d := P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) in *. set (qq := Q) in *.
    set (ev := EvEK p (xq i)) in *. set (ev' := EvEK p (xq (S i))) in *. clearbody xp d qq ev ev'. lia.
Qed.
Lemma gbc : Z.of_N (gBv K) + Z.of_N (cOvv K) = 2 * Z.of_nat p + 8.
Proof.
  pose proof (lev_p m0 l Hm HN HL) as E.
  assert (K1 : k1 (2 * p + 4) = 2 * Z.of_nat p + 4).
  { destruct (Nat.eq_dec m0 1) as [->|Hne].
    - cbn [pk] in E. replace p with 242%nat by (cbn in E; lia). exact k1_488.
    - destruct (statsE m0 p ltac:(lia) E) as (_ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. }
  unfold KfL. cbn [gBv cOvv]. rewrite nat_N_Z.
  replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia. rewrite cells0_k, cOv_k.
  replace (S (2 * p + 3)) with (2 * p + 4)%nat by lia. rewrite K1. lia.
Qed.
Lemma gK_val x g : gK p K x g = Z.of_N g - EvEK p x - 6 * Z.of_nat p - 20.
Proof. pose proof gbc as G. unfold gK. lia. Qed.
Lemma aK_val x G : aK p K x G = EvEK p x + Z.of_N G + 2 * L + 3 * Z.of_nat p + 20.
Proof.
  destruct (EvF_lv m0 l Hm HN HL) as [_ Ecw]. destruct HN as (Hp & _). pose proof (qKv_k p Hp) as Eq.
  unfold aK. rewrite Ecw. lia.
Qed.
Definition Good (i : nat) (Fb : N) : Prop := (4100 <= Fb)%N /\ EV i + 6 * Z.of_nat p + 20 <= Z.of_N Fb.
Lemma zA_bd i : (i < k)%nat -> zAi i <= - 538 * a - 266 /\ 0 <= 5 * L + 4 * zAi i /\ zAi (S i) = 16 * zAi i + 678 + 2310 * a /\ 0 <= 7 * L + zAi (S i).
Proof.
  intro Hi. destruct (z_closed m0 l Hm HN HL i) as [A1 _]. destruct (z_closed m0 l Hm HN HL (S i)) as [A2 _].
  pose proof (pb i Hi) as PB. pose proof (lev_am m0 l Hm HN HL) as Am.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (E := 16 ^ Z.of_nat i) in *.
  replace (- (3312 + 5760 * a) * (16 * E)) with (- 52992 * E - 92160 * (a * E)) in A2 by ring.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * (a * E)) in A1 by ring.
  replace ((3 * a + 1) * E) with (3 * (a * E) + E) in PB by ring.
  assert (AE5 : 5 * E <= a * E) by (apply mul_ge5; lia).
  assert (AE1 : a <= a * E) by (apply mul_ge1; lia).
  set (ae := a * E) in *. set (za := zAi i) in *. set (za' := zAi (S i)) in *. clearbody E ae za za'. lia.
Qed.
Lemma FbZ_val i : (i < k)%nat -> FbZ p c K kap gA gB i = EV i - 24 * L - 12 * zAi i - 1976 * a - 588.
Proof.
  intro Hi. destruct (levC m0 l Hm HN HL) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HN HL i) as [_ B1]. destruct (zA_bd i Hi) as (Z1 & Z2 & _).
  pose proof (GZ_val i) as EG. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  unfold FbZ, eBeZ, n3Z. rewrite aK_val, Z2N.id by (rewrite EG; lia). rewrite EG, B1, EKd, EWB, ECB. cbv beta. lia.
Qed.
Lemma good_S i : (i < k)%nat -> Good (S i) (Z.to_N (FbZ p c K kap gA gB i)).
Proof.
  intro Hi. unfold Good. cbv beta. rewrite (FbZ_val i Hi). destruct (EV_bd i Hi) as [EB ED]. destruct (zA_bd i Hi) as (Z1 & Z2 & _).
  pose proof P4_big as PG. pose proof Q_big as QG. pose proof P4_L as PL. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_Lp m0 l Hm HN HL) as Lp16.
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (M : P4 * 13248 <= P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)).
  { apply Z.mul_le_mono_nonneg_l; [lia|]. assert (0 <= a * 16 ^ Z.of_nat i) by (apply Z.mul_nonneg_nonneg; lia).
    replace ((13248 + 23040 * a) * 16 ^ Z.of_nat i) with (13248 * 16 ^ Z.of_nat i + 23040 * (a * 16 ^ Z.of_nat i)) by ring. lia. }
  replace (32 * P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) with (32 * (P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i))) in ED by ring.
  cbv beta in *.
  set (d := P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) in *. set (ev := EvEK p (xq i)) in *. set (ev' := EvEK p (xq (S i))) in *.
  set (qq := Q) in *. set (pp := P4) in *. set (za := zAi i) in *. clearbody d ev ev' qq pp za.
  split; [|rewrite Z2N.id]; lia.
Qed.
Section NA.
Hypothesis HNA : lNA l <= WB p.
Lemma spC_ok i Fb : (i < k)%nat -> Good i Fb ->
  spC p c K gA gB (lNA l) 0 i (zAi i) (zBi i) (xq i) Fb = true.
Proof.
  intros Hi [HF1 HF2]. destruct (levC m0 l Hm HN HL) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HN HL i) as [_ B1]. destruct (zA_bd i Hi) as (Z1 & Z2 & Z3 & Z4).
  destruct (z_even m0 l Hm HN HL i) as [VA VB].
  destruct (z_closed m0 l Hm HN HL 0) as [A0 B0]. destruct (z_closed m0 l Hm HN HL 1) as [A01 _].
  change (16 ^ Z.of_nat 0) with 1 in A0. change (16 ^ Z.of_nat 1) with 16 in A01.
  pose proof (GZ_val i) as EG. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  pose proof (lev_Lp m0 l Hm HN HL) as Lp16. destruct (EV_bd i Hi) as [EB _].
  pose proof P4_big as PG. pose proof Q_big as QG. pose proof P4_L as PL. pose proof (lev_L4 m0 l Hm HN HL) as L4.
  pose proof (orbit i) as EO. unfold xZ in EO.
  unfold spC. cbv zeta.
  change (cUA c + (4 * zAi i + (gdZ p - WA p) + cCA c)) with (GZ p c gA gB i) in *.
  assert (EX : (EvF K - (GZ p c gA gB i - 2) =? Z.of_N (xq i + 2 * p4 (S p))) = true).
  { apply Z.eqb_eq. rewrite N2Z.inj_add, N2Z.inj_mul, lin3e29_chain.p4_Z. change (Z.of_N 2) with 2. (clear - EO; lia). }
  rewrite EX, aK_val, gK_val, Z2N.id by (rewrite EG; lia).
  unfold mok, gdZ. rewrite VA, VB, EG, B1, EUA, EUB, ECA, ECB, ETA, ETB, EKd, EWA, EWB, <- L4. cbv beta in *.
  assert (EN : (0 <=? (if Nat.eqb i 0 then EvEK p (xq i) + (6 * L + 4 * zAi i + 414 * a + 114) + 2 * L + 3 * Z.of_nat p + 20 - 2
                       else 24 * L + 8 - (9 * Z.of_nat p + 14) - 3 * zAi 1)) = true).
  { apply Z.leb_le. destruct (Nat.eqb i 0); set (ev := EvEK p (xq i)) in *; set (qq := Q) in *; set (pp := P4) in *;
      set (za := zAi i) in *; set (za1 := zAi 1) in *; set (za0 := zAi 0) in *; clearbody ev qq pp za za1 za0; lia. }
  rewrite EN.
  set (ev := EvEK p (xq i)) in *. set (qq := Q) in *. set (pp := P4) in *. set (za := zAi i) in *.
  set (za1 := zAi 1) in *. set (za0 := zAi 0) in *. set (zb0 := zBi 0) in *. set (na := lNA l) in *.
  clearbody ev qq pp za za1 za0 zb0 na. clear EX EN EO.
  repeat (apply andb_true_intro; split); try reflexivity; first [apply Z.leb_le | apply N.leb_le]; (first [clear - A0 A01 Am B0 EB EWB HF1 HF2 HNA Hm PG PL Pa QG Z1 Z3 Z4; lia | clear - A01 Am Hm Pa Z1; lia | clear - A01 PG PL Z1 Z3 Z4; lia | clear - A01 PG PL Pa Z1 Z3 Z4; lia | clear - HF1; lia | clear - HF2; lia | clear - A01 EB PG PL Pa QG Z1 Z3 Z4; lia | clear - A0 PG PL Pa Z3 Z4; lia | clear - A0 Am Hm Z1; lia | clear - A0 EB PG PL Pa QG Z1; lia | clear - A01 EB PG PL Pa QG Z1; lia | clear - A0 A01 B0 EWB HNA PG PL Pa Z1 Z3 Z4; lia | clear - A0 A01 B0 PG PL Pa Z1 Z3 Z4; lia | lia]).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx lin3e35_kap.P0K lin3e9_inv.mZ.
Lemma spL_ok_real n : forall i Fb, (i + n <= k)%nat -> Good i Fb ->
  spL p c K kap gA gB (lNA l) 0 n i (zAi i) (zBi i) (xq i) Fb = true.
Proof.
  induction n as [|n IH]; intros i Fb Hi HG; [reflexivity|].
  cbn [spL]. rewrite (spC_ok i Fb ltac:(lia) HG). cbn [andb].
  rewrite <- zA_S, <- zB_S.
  change (16 * xq i - DKap (m0 + 2))%N with (xq (S i)).
  change (Z.to_N (4 * zBi i + ((aK p K (xq i) (Z.to_N (cUA c + (4 * zAi i + (gdZ p - WA p) + cCA c))) - 2) - WB p) + cCB c - cKd c))
    with (Z.to_N (FbZ p c K kap gA gB i)).
  apply IH; [lia|]. apply good_S. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx lin3e35_kap.P0K lin3e9_inv.mZ.
Theorem body_from k0 n Fb0 : (k0 + n <= k)%nat -> Good k0 Fb0 -> lin3e23_seq.bodyB p c K kap gA gB (lNA l) 0 k0 n Fb0 = true.
Proof.
  intros Hk HG. unfold lin3e23_seq.bodyB. apply andb_true_intro. split.
  - apply (affL_le p c k); [lia|]. apply kStop_affL.
  - apply spL_ok_real; [lia | exact HG].
Qed.
Theorem body_real Fb0 : Good 0 Fb0 -> lin3e23_seq.bodyB p c K kap gA gB (lNA l) 0 0 k Fb0 = true.
Proof. apply body_from. lia. Qed.
End NA.
End Real.
End lin3e74_cyc.

Module lin3e74_ctr.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d25_train lin3d26_debris lin3d28_dd lin3d44_partial lin3e22_chk lin3e23_body
 lin3e23_seq lin3e25_body lin3e56_memo lin3e63_step lin3e65_const lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq
 lin3e69_stop lin3e22_stop lin3e71_step lin3e74_cyc.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section Ctr.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Variable k0 : nat.
Hypothesis Hk0 : (k0 < kOf l)%nat.
Local Notation FbK Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) k0 Fb0 (kOf l - k0)).
Local Notation RSK Fb0 R0 := (RS (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) (xqN (m0 + 2)) k0 Fb0 R0 (kOf l - k0)).
Lemma HNl : NumL l. Proof using HR. exact (proj1 (proj2 HR)). Qed.
Lemma HLl : LockedL m0 l. Proof using HR. exact (proj1 (proj2 (proj2 HR))). Qed.
Theorem counter_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l k0 Fb0 ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->* SA p KAc gAn gBn k (FbK Fb0) (RSK Fb0 R0).
Proof.
  intros HW HF HG. destruct HR as ((HKA & HKB & MA & MB & _) & HN & HL & HNA). destruct HN as (Hp & HgA & HgB & HC).
  pose proof (k_le m0 l Hm HNl HLl) as KL. pose proof (lev_pa m0 l Hm HNl HLl) as Pa. pose proof (lev_am m0 l Hm HNl HLl) as Am.
  pose proof (counter_okF p c K kap gA gB (lNA l) 0 Hp HgA HgB HC (kOK_KfL p Hp) KAc KBc (m0 + 5)%nat jw j0 k0 (k - k0)%nat Fb0 R0 HF HKA HKB MA
           (MB (Z.to_nat 0)) HW ltac:(lia) ltac:(lia) ltac:(lia) (body_from m0 l Hm HNl HLl HNA k0 (k - k0) Fb0 ltac:(lia) HG)) as X.
  replace (k0 + (k - k0))%nat with k in X by lia. exact X.
Qed.
Definition StopSt (Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (lin3t_round.tc lin3t_round.t1 *> [S0]^^(Z.to_nat (24 * L + zAi k)) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Theorem stop_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l k0 Fb0 ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->* StopSt (FbK Fb0) (RSK Fb0 R0).
Proof.
  intros HW HF HG. eapply evstep_trans; [exact (counter_real jw j0 Fb0 R0 HW HF HG)|].
  destruct HNl as (Hp & HgA & HgB & HC). destruct (levC m0 l Hm HNl HLl) as (EUA & _).
  unfold StopSt. rewrite <- EUA.
  exact (lin3e23_end.stop_ok p c gA gB KAc k _ _ Hp HgA HgB HC (kStop_affL _ _ _ _)).
Qed.
Lemma FbK_val Fb0 : Z.of_N (FbK Fb0) = EvEK p (xqN kap kk) - 24 * L - 12 * zAi kk - 1976 * a - 588 /\ (4100 <= FbK Fb0)%N.
Proof.
  pose proof (Skk m0 l Hm HNl HLl) as ES. pose proof (kOf_ge2 m0 l Hm HNl HLl) as K2.
  assert (Hk : (kk < k)%nat) by lia.
  pose proof (FbZ_val m0 l Hm HNl HLl kk Hk) as EF. destruct (good_S m0 l Hm HNl HLl kk Hk) as [G1 G2].
  assert (EQ : FbK Fb0 = Z.to_N (FbZ p c K kap gA gB kk)).
  { replace (k - k0)%nat with (S (kk - k0)) by lia. cbn [FbQ]. replace (k0 + (kk - k0))%nat with kk by lia. reflexivity. }
  rewrite EQ. split; [|exact G1]. rewrite Z2N.id; [exact EF|]. lia.
Qed.
End Ctr.
End lin3e74_ctr.

Module lin3e73_lke.
Import lin3t_round lin3k_phi lin3b1_jump lin3d16_seeds lin3e16_child lin3e19_cert lin3s7_blk lin3e23_seq lin3e56_memo lin3e63_step lin3e35_cst
 lin3e69_lci lin3d25_window lin3e0_fastphi lin3m3_reent lin3e55_off lin3e55_chk lin3e70_chk lin3e70_alg lin3e70_step.
Local Open Scope Z_scope.
Lemma SWN_k1 n : Z.of_nat (lin3d25_window.SWN n) = k1 n.
Proof. rewrite lin3d25_window.SWN_eq. apply SW_k1. Qed.
Lemma SWF_k1 n : Z.of_nat (lin3m2_rcfg.SWF n) = k1 n.
Proof. rewrite lin3m2_rcfg.SWF_eq. apply SW_k1. Qed.
Lemma betaN_k P : lin3d39_inst.betaN P = k1 (S P) - 4 * k1 P - 6 * Z.of_nat P - 6.
Proof. unfold lin3d39_inst.betaN, lin3d39_inst.c1N. rewrite !SWN_k1. lia. Qed.
Lemma cAN_k P : lin3d39_inst.cAN P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. rewrite <- lin3s13_konst.cAN13_eq. apply cAN13_k. Qed.
Lemma UoN_k n : (1 <= n)%nat -> UoN n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. intro H. rewrite (UoN_gen n H). reflexivity. Qed.
Lemma pw2_k n : lin3s2_train.pw2 n = 6 * LN_ n + 2.
Proof. unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. apply pow_L. Qed.
Lemma Kturn_k n : lin3m2_rcfg.KturnF n = 6 * LN_ n - k1 (S n) + k1 n.
Proof. unfold lin3m2_rcfg.KturnF. rewrite Z.shiftl_1_l, pow_L, !SWF_k1. unfold LN_. lia. Qed.
Lemma KdC_k n : (1 <= n)%nat -> lin3s6_kd.KdC n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. intro H. rewrite (KdC_gen n H). reflexivity. Qed.
Lemma qKz_k j : qKz j = 2 * LN_ (S j) - 10 - 2 * Z.of_nat j.
Proof.
  unfold qKz. pose proof (lin3e17_law.LpN_Z (S j)) as E. unfold LN_.
  replace (2 * 4 ^ Z.of_nat (S (S j)) - 32 - 6 * Z.of_nat j) with ((2 * Z.of_N (LpN (S j)) - 10 - 2 * Z.of_nat j) * 3) by lia.
  apply Z.div_mul. lia.
Qed.
Lemma frW_k M : Z.of_N (lin3s7_blk.cellsW (frW M)) = k3 M.
Proof. unfold frW. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma cOfr_k n : (1 <= n)%nat ->
  Z.of_nat (lin3b1_jump.rl (enc (lin3e1b_fastphi2.phiONW2 n (2 * LpF n - 2)))) = 6 * Z.of_nat n + 11 + k3 n.
Proof.
  intro H. pose proof (cO_gen n H) as E. unfold cO, lin3e21_pass.s0N in E.
  rewrite lin3s5_child.phiONW2_eq, lin3e0_fastphi.LpF_eq. exact E.
Qed.
Lemma FcN_k Q : FcN Q = -4 * k1 Q - 12 * Z.of_nat Q - 17.
Proof.
  unfold FcN. rewrite betaN_k. unfold lin3b2_fast.cellsP. cbn [lin3e1b_fastphi2.phiFNW2 fst snd].
  rewrite lin3s5_child.phiONW2_eq. pose proof (cO0_k (S Q)) as E. unfold cO in E.
  rewrite Nat2Z.inj_add, E. change (Z.of_nat (tlen t1)) with 1. lia.
Qed.
Lemma mCE_k p : (1 <= p)%nat -> mCE p = 6 * LN_ p - 30 * Z.of_nat p - 61 - 15 * k1 (S p).
Proof.
  intro Hp. unfold mCE, mRzF, mReN, cstepN. rewrite (cOfr_k (S p) ltac:(lia)), (UoN_k (S p) ltac:(lia)), FcN_k, betaN_k.
  rewrite lin3e0_fastphi.LpF_eq. change (Z.of_nat (tlen t1)) with 1. rewrite N2Z.inj_mul. fold (LN_ p). change (Z.of_N 6) with 6.
  rewrite LN_S. lia.
Qed.
Theorem cnC_tb M q : (2 <= q)%nat -> cnC M q true = cnC M q false.
Proof.
  intro Hq. unfold cnC. rewrite !qKz_k, lin3e0_fastphi.LpF_eq.
  replace (S (q - 1)) with q by lia. replace (S (q - 1 - 1)) with (q - 1)%nat by lia.
  assert (EL : LN_ q = 4 * LN_ (q - 1) + 1) by (replace q with (S (q - 1)) at 1 by lia; apply LN_S).
  pose proof (lin3e9_unit.LpN_ge5 (q - 1) ltac:(lia)) as H5. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_mul. fold (LN_ (q - 1)).
  lia.
Qed.
Lemma cnC_k p tb : (2 <= p)%nat -> cnC (S (S p)) p tb = k3 (S (S p)) + 2 * LN_ p - 2 * Z.of_nat p - 2.
Proof.
  intro Hp. destruct tb; [|rewrite <- (cnC_tb (S (S p)) p Hp)]; unfold cnC; rewrite frW_k, qKz_k;
    replace (S (p - 1)) with p by lia; lia.
Qed.
Theorem LkE_gen p tb : (2 <= p)%nat ->
  LkE p (cstF p) tb - (54 * Z.of_nat p + 21 + 6 * lin3s9_uo.UoQ p) = 3 * lciD p.
Proof.
  intro Hp. unfold LkE, cstF, lciD. cbn [cUA cCA cUB]. unfold KdmE.
  rewrite (cnC_k p tb Hp), (UoN_k (S (S p)) ltac:(lia)), (UoN_k (S p) ltac:(lia)), (UoN_k p ltac:(lia)).
  rewrite betaN_k, pw2_k, cAN_k, WA_k, cAN13_k, (mCE_k p ltac:(lia)), Kturn_k, (KdC_k (p - 1) ltac:(lia)).
  rewrite !(UoQ_k (S p) ltac:(lia)), !(UoQ_k p ltac:(lia)).
  replace (S (S p) + p + 3)%nat with (S (2 * p + 4)) by lia.
  rewrite cells0_k, cOv_k, cO0_k, (U16c_k (2 * p + 4) ltac:(lia)), FF_k.
  rewrite lin3e0_fastphi.LpF_eq, N2Z.inj_mul. fold (LN_ p). change (Z.of_N 6) with 6.
  replace (S (p - 1)) with p by lia.
  assert (EL : LN_ p = 4 * LN_ (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; apply LN_S).
  rewrite !LN_S, EL.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia.
  set (L1 := LN_ (p - 1)). set (L2 := LN_ (2 * p + 4)).
  set (a0 := k1 (p - 1)). set (a := k1 (S p)). set (b := k3 (S p)). set (cc := k1 p). set (d := k3 p).
  set (a2 := k1 (S (S p))). set (b2 := k3 (S (S p))). set (e1 := k1 (2 * p + 4)). set (e3 := k3 (2 * p + 4)).
  set (f := k1 (2 * p + 5)). set (g := k1 (4 * p + 11)). set (db := Z.of_nat (debc (2 * p + 4))).
  replace (Z.of_nat (S p)) with (Z.of_nat p + 1) by lia.
  replace (Z.of_nat (S (S p))) with (Z.of_nat p + 2) by lia.
  replace (Z.of_nat (p - 1)) with (Z.of_nat p - 1) by lia.
  replace (Z.of_nat (4 * p + 11)) with (4 * Z.of_nat p + 11) by lia.
  replace (Z.of_nat (2 * p + 4)) with (2 * Z.of_nat p + 4) by lia.
  clearbody L1 L2 a0 a b cc d a2 b2 e1 e3 f g db. lia.
Qed.
Lemma LkE_c p c tb : cstOK p c = true -> LkE p c tb = LkE p (cstF p) tb /\ cUB c = lin3s9_uo.UoQ p.
Proof.
  intro H. unfold cstOK in H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx end.
  split; [|symmetry; assumption]. unfold LkE, cstF. cbn [cUA cCA cUB].
  repeat match goal with Hx : _ = _ |- _ => rewrite Hx; clear Hx end. reflexivity.
Qed.
Lemma LCIE_spec l : LCIE l = true <->
  LkE (lp l) (lc l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) = 54 * Z.of_nat (lp l) + 21 + 6 * cUB (lc l).
Proof. unfold LCIE. apply Z.eqb_eq. Qed.
Theorem LCIE_iff l : (2 <= lp l)%nat -> cstOK (lp l) (lc l) = true -> (LCIE l = true <-> lciD (lp l) = 0).
Proof.
  intros Hp HC.
  destruct (LkE_c (lp l) (lc l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) HC) as [E1 E2].
  pose proof (LkE_gen (lp l) (tbE (S (S (lp l))) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))) Hp) as E.
  rewrite LCIE_spec, E1, E2. lia.
Qed.
Theorem LCIE_all m l : S (lp l) = pk (S m) -> cstOK (lp l) (lc l) = true -> LCIE l = true.
Proof.
  intros E HC. apply (LCIE_iff l); [cbn [pk] in E; lia | exact HC | exact (lciD_all m (lp l) E)].
Qed.
End lin3e73_lke.

Module lin3e84_gen.
Import lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_lock lin3d20_eA lin3d24_leftend lin3d25_comp lin3d25_train
 lin3d27_death lin3d28_dd lin3d38_level0 lin3m1_shed lin3e23_body lin3e23_end lin3e25_body lin3e25_sim lin3e57_ev lin3e57_fun lin3e65_tail
 lin3e65_const lin3e67_pre lin3e67_next lin3e70_next.
Local Open Scope Z_scope.
Section PinchG.
Variables (m : nat) (K1n : list nat) (tp tA : N).
Local Notation Q := (pk (S m)).
Local Notation p' := (pk (S m) - 1)%nat.
Local Notation gAn' := (lin3e67_next.gAn' m).
Hypothesis HK1 : Forall (le 2%nat) K1n.
Hypothesis Htp : (3 <= tp)%N.
Hypothesis HtA : (3 <= tA)%N.
Hypothesis PA : PreI K1n Q tA tA (eAk (S m)).
Hypothesis LBA : Z.of_N tp - Z.of_N tA = eBk (S m) - eAk (S m).
Hypothesis HzA : 0 <= Uout (pk (S m)) + zAk m.
Hypothesis HGs : Z.of_nat (tokB1 m - 2) <= Z.of_nat gAn' + Z.of_nat (6 * Lp p').
Definition GsP : nat := (gAn' + 6 * Lp p' - (tokB1 m - 2))%nat.
Lemma hP_val : Z.of_nat (6 * Lp p') = Hblank Q (eAk (S m)) 1 GsP.
Proof.
  pose proof (hA_valg m tp tA Htp HtA HzA) as E. unfold Hblank in *. unfold GsP. lia.
Qed.
Lemma Fin_far (q : nat) (Fb : nat) R : Fin R -> Fin (trainR (lin3d32_climb.hc q) (Dd *> [S0]^^Fb *> R)).
Proof.
  intros [X ->]. exists (trN (hcN q) (DdR ++ (S0, N.of_nat Fb) :: X)).
  rewrite far_den, Nat2N.id. reflexivity.
Qed.
Lemma second_part (Fb : nat) R : Fin R ->
  Barr0 (retS ([2%nat; N.to_nat tA] ++ K1n) ([S0]^^(6 * Lp p') *> trainR (lin3d32_climb.hc (p' - 1)) (Dd *> [S0]^^Fb *> R))) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (N.of_nat Fb) R.
Proof.
  intro HR.
  pose proof (Fin_far (p' - 1) Fb R HR) as HX.
  destruct (PA (6 * Lp p')%nat _ HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (sA_range (S m)) as [S1 S2]. destruct (U_eA (S m)) as [U1 U2].
  destruct (regimes (S m)) as (HT & _).
  pose proof (pk_ge (S m)) as HQ.
  destruct (child_comp1 Q (eAk (S m)) sf nf (sA (S m)) gf (6 * Lp p') GsP (ls 0inf (K1n ++ KA))
              (trainR (lin3d32_climb.hc (p' - 1)) (Dd *> [S0]^^Fb *> R))
              ltac:(lia) HsL HT (eA_mod4 (S m)) ltac:(lia) U1 ltac:(lia) (C1_at_sA (S m)) Eg hP_val) as (mm & Hm & R2).
  rewrite (Vreg_lin Q nf sf HsL) in Hm.
  assert (ES : Sc Q = eAk (S m) - dk (S m)) by (unfold eAk; lia).
  assert (EF : Fc Q = eBk (S m) + 3 * eAk (S m) - 24 - dk (S m)) by (unfold eBk; lia).
  assert (Etok : (3 + mm)%nat = N.to_nat tp).
  { rewrite ES, EF in Hm. clear - Hm EN LBA Htp. lia. }
  rewrite Etok in R2.
  unfold Start. rewrite !Nat2N.id.
  replace (S p') with Q by lia.
  change (ls 0inf (([2%nat; N.to_nat tp] ++ K1n) ++ KA)) with (ls 0inf ((2%nat :: N.to_nat tp :: K1n) ++ KA)).
  rewrite (ls_two 0inf 2 (N.to_nat tp) K1n KA).
  eapply progress_trans; [exact R1 | exact R2].
Qed.
Theorem pinch_gen (t : N) (e : Z) (G : nat) X : PreI K1n Q tA t e ->
  0 <= Uout p' + e - Kturn p' -> Kd p' <= e - Kturn p' -> Fin X ->
  Barr0 (retS ([2%nat; N.to_nat t] ++ K1n) ([S0]^^G *> X)) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (Z.to_N (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X).
Proof.
  intros PT H1 H2 HX.
  pose proof (pk_ge (S m)) as HQ.
  destruct (PT G X HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  assert (HR : Fin (mk6 *> [S0]^^G *> X)) by (apply Fin_app; apply Fin_pow; exact HX).
  pose proof (child_die p' sf e gf K1n nf (mk6 *> [S0]^^G *> X) ltac:(lia)
                ltac:(replace (S p') with Q by lia; exact HsL) HK1
                ltac:(replace (S p') with Q by lia; exact Eg) H1 H2) as R2.
  replace (S p') with Q in R2 by lia.
  rewrite (hc_p p' ltac:(lia)) in R2. cbn [trainR] in R2.
  assert (E2 : (S (mS sf nf) = N.to_nat tA - 2)%nat) by (unfold mS; lia).
  rewrite E2 in R2.
  pose proof (second_part (Z.to_nat (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X) HR) as R3.
  change (retS ([2%nat; N.to_nat tA] ++ K1n) ?v) with (retS (2%nat :: N.to_nat tA :: K1n) v) in R3.
  rewrite retS_two in R3.
  replace (N.of_nat (Z.to_nat (e - Kturn p' - Kd p'))) with (Z.to_N (e - Kturn p' - Kd p')) in R3 by lia.
  eapply progress_trans; [exact R1|].
  eapply progress_trans; [exact R2 | exact R3].
Qed.
Theorem pinch_gap (a : N) (e : Z) (G : nat) X : PreI K1n Q tA (a + 2) e ->
  0 <= Uout p' + e - Kturn p' -> Kd p' <= e - Kturn p' -> Fin X ->
  Barr0 (retS K1n ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  Start p' ([2%nat; N.to_nat tp] ++ K1n) (N.of_nat GsP) (Z.to_N (e - Kturn p' - Kd p')) (mk6 *> [S0]^^G *> X).
Proof.
  intros PT H1 H2 HX.
  pose proof (pinch_gen (a + 2) e G X PT H1 H2 HX) as R.
  change (retS ([2%nat; N.to_nat (a + 2)] ++ K1n) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K1n) v) in R.
  rewrite retS_two in R.
  replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in R by lia.
  exact R.
Qed.
End PinchG.
End lin3e84_gen.

Module lin3e84_odd.
Import lin3r_rules lin3k_phi lin3b1_jump lin3c3_marker lin3d16_seeds lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0
 lin3e16_child lin3e23_body lin3e23_seq lin3e25_body lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const lin3e65_tp
 lin3e65_lock lin3e67_pre lin3e67_next lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop lin3e69_size lin3e69_step
 lin3e71_cert lin3e71_step lin3e70_next lin3e84_gen.
Local Open Scope Z_scope.
Lemma LN_S q : LN_ (S q) = 4 * LN_ q + 1.
Proof.
  pose proof (lin3e17_law.LpN_Z q) as E1. pose proof (lin3e17_law.LpN_Z (S q)) as E2. fold (LN_ q) in E1. fold (LN_ (S q)) in E2.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia. lia.
Qed.
Lemma pw2_LN q : lin3s2_train.pw2 q = 6 * LN_ q + 2.
Proof.
  unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. pose proof (lin3e17_law.LpN_Z q) as E. fold (LN_ q) in E.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E by lia.
  replace (Z.of_nat (2 * q + 3)) with (2 * Z.of_nat q + 3) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 2) with 4. change (2 ^ 3) with 8. lia.
Qed.
Lemma Lp_LN q : Z.of_nat (Lp q) = LN_ q.
Proof. unfold LN_. rewrite (LpN_eq q). lia. Qed.
Section Lev.
Variables (m : nat) (l : Lv).
Hypothesis Hm : (1 <= m)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m l.
Local Notation p := (lp l).
Local Notation L := (LN_ (lp l)).
Lemma lev_Q : pk (S m) = S p. Proof. destruct HL as (E & _). lia. Qed.
Lemma lev_U : Uout (S p) = 24 * L /\ Uout p = 6 * L - 2 /\ Kd p = 2 * L - 3 * Z.of_nat p.
Proof.
  destruct HN as (Hp & _ & _ & HC). destruct (cstOK_ok p (lc l) Hp HC) as (EUA & EUB & _ & _ & _ & _ & EKd).
  destruct (levC m l Hm HN HL) as (A & B & _ & _ & _ & _ & D & _). lia.
Qed.
Lemma lev_gA : Z.of_nat (gAn' m) = 24 * L - 266 - 538 * aL m.
Proof.
  destruct lev_U as (EU & _). pose proof (lev_Lp m l Hm HN HL) as HLp. pose proof (lev_pa m l Hm HN HL) as Pa.
  unfold gAn'. rewrite lev_Q, EU. unfold zAk. lia.
Qed.
Lemma lev_Gs : Z.of_nat (tokB1 m - 2) <= Z.of_nat (gAn' m) + Z.of_nat (6 * Lp (pk (S m) - 1)) /\
  Z.of_nat (GsP m) = 6 * L - 298 * aL m - 122.
Proof.
  pose proof lev_gA as EG. pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  rewrite <- lin3s2_train.pw2_eq, lev_Q, pw2_LN, LN_S in ET. fold (aL m) in ET.
  pose proof (lev_Lp m l Hm HN HL) as HLp. pose proof (lev_pa m l Hm HN HL) as Pa.
  assert (E6 : Z.of_nat (6 * Lp (pk (S m) - 1)) = 6 * L).
  { rewrite lev_Q. replace (S p - 1)%nat with p by lia. rewrite Nat2Z.inj_mul, Lp_LN. reflexivity. }
  assert (H2 : (2 <= tokB1 m)%nat) by (unfold tokB1; lia).
  unfold GsP. split; lia.
Qed.
End Lev.
#[local] Set Default Proof Using "All".
Section Odd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation K := (KfL (lp l)).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation K1 := (K1n (lp l) (lgA l) (lgB l) (Nat.pred (kOf l)) (map N.to_nat (lTkA l))).
Local Notation l' := (nextO (S m0) l).
Local Notation p' := (4 * lp l + 10)%nat.
Lemma HNl : NumL l. Proof. destruct HR as (_ & H & _). exact H. Qed.
Lemma HLl : LockedL m0 l. Proof. destruct HR as (_ & _ & H & _). exact H. Qed.
Lemma real_next : RealL (S m0) l'. Proof. exact (stepO_inv m0 l Hm Ho HR). Qed.
Lemma Ekk : S kk = kOf l. Proof. pose proof (kOf_ge2 m0 l Hm HNl HLl). lia. Qed.
Lemma lock_odd : 15 * tAz l - tpF15 p c K gA gB kk 0 = 15 * eAz (S m0).
Proof.
  destruct HR as (HS & HN & HL & HNA).
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  assert (Htp : F * F + 6 <= tpz (S m0) l).
  { unfold tpz, eBz, eAz, aL. set (x := F * F) in *. clearbody x. lia. }
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ Htp) as [P1 R1]. destruct (pref_ok m0 l Hm HN HL Ho HNA _ HtA) as [P2 R2].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  assert (H4100 : (4100 <= Fb2L (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l) (Nat.pred (kOf l)))%N) by lia.
  pose proof (stopB_odd m0 l Hm HN HL _ Ho H4100) as S2.
  pose proof (Yg_val m0 l Hm HN HL) as EY.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (certF2_real m0 l HL) as HC.
  assert (HB : oddC (S m0) (mkW (m0 + 5) (m0 + 5) (m0 + 6) (m0 + 5) (m0 + 5) (m0 + 6)
                      (lin3e68_cert.krw (Z.to_N (80 * aL m0 + 28)) (qW m0) (qW m0) (sW m0)) (jW m0) (jW m0) 0
                      (lin3e68_cert.r1W (2 * lp l + 4) (a1W m0)) (lin3e68_cert.k2w (a1W m0) 1)) l = true).
  { unfold oddC. cbn [wk0 wjw1 wjw wj0 wj1 wj2 wkr wk0c wj wh1 wr1 wk2].
    apply and16.
    - apply Nat.eqb_eq. exact (Qn_pk m0 (lp l) Ep).
    - apply Nat.leb_le. exact (kOf_ge2 m0 l Hm HN HL).
    - apply kOK_KfL. destruct HN as (Hp & _). exact Hp.
    - exact P1.
    - exact P2.
    - exact S2.
    - apply debB_lv.
    - apply Z.leb_le. rewrite EY. unfold aL. lia.
    - apply N.leb_le. lia.
    - rewrite EY. exact HC.
    - exact R1.
    - exact R2.
    - apply LN_all.
    - exact (lvU m0 (lp l) Ep).
    - exact (lvK m0 (lp l) Ep).
    - exact (lvG m0 (lp l) Ep). }
  destruct HN as (Hp & HgA & HgB & HCs). destruct HL as (E & HL2).
  pose proof (lock_from_LCI m0 _ l (conj Hp (conj HgA (conj HgB HCs))) (conj E HL2) HB (LCI_all m0 l E HCs)) as HLk.
  unfold lockB in HLk. apply Z.eqb_eq in HLk. rewrite <- tpF15_f in HLk. exact HLk.
Qed.
Theorem preI_odd (t : Z) : F * F + 6 <= t ->
  PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (Z.to_N t) (t - tAz l + eAz (S m0)).
Proof.
  intro Ht. destruct HR as (HS & HN & HL & HNA). destruct HS as (HKA & HKB & MA & MB & _).
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ Ht) as [P1 R1].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  assert (H4100 : (4100 <= Fb2L (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l) (Nat.pred (kOf l)))%N) by lia.
  pose proof (stopB_odd m0 l Hm HN HL _ Ho H4100) as S2.
  pose proof (Yg_val m0 l Hm HN HL) as EY.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (certF2_real m0 l HL) as HC. rewrite <- EY in HC.
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  pose proof lock_odd as HLk.
  destruct HN as (Hp & HgA & HgB & HCs).
  pose proof (kOK_KfL p Hp) as HK.
  assert (Haff : affL p c (S kk) (gA - cUA c) (gB - cUB c) = true) by (rewrite Ekk; apply kStop_affL).
  assert (LN : 15 * (Z.of_N (Z.to_N (tAz l)) - 6) = N15 p c K gA gB kk).
  { rewrite (N15_f p c K gA gB kk Hp HK). pose proof (LN_all p c K gA gB kk) as H. apply Z.eqb_eq in H. unfold tAz.
    assert (0 <= N15f p c K gA gB kk / 15 + 6) by (pose proof HtA as H0; unfold tAz in H0; assert (0 <= F * F) by nia; lia).
    rewrite Z2N.id by assumption. exact H. }
  assert (Et : Z.of_N (Z.to_N t) = t) by (assert (0 <= F * F) by nia; lia).
  unfold roomZ in R1. apply andb_prop in R1 as [RB1 RB2]. apply Z.leb_le in RB1, RB2.
  rewrite lin3e16_chk.U16c_eq in RB1. change (Z.of_nat 4) with 4 in RB1.
  rewrite <- Et in RB1, RB2.
  intros G X HX.
  exact (child_t p c K gA gB (lNA l) 0 kk KAc KBc (S m0) Hp HgA HgB HCs HK Haff
           ltac:(pose proof (kOf_ge2 m0 l Hm (conj Hp (conj HgA (conj HgB HCs))) HL); lia)
           HKA HKB MA (MB O) (Qn_pk m0 p Ep) (m0 + 5)%nat (m0 + 5)%nat (m0 + 6)%nat (m0 + 5)%nat (m0 + 5)%nat (m0 + 6)%nat _ _ _ _ _ _
           0%N (Z.to_N (tAz l)) S2 (debB_lv p) ltac:(rewrite EY; unfold aL; lia) ltac:(lia) HC LN
           (Z.to_N t) (t - tAz l + eAz (S m0)) G X P1 ltac:(lia) RB2 ltac:(rewrite Et; lia) HX).
Qed.
Definition cFz : Z := tAz l + 8 * LN_ p' - 3 * Z.of_nat p' + 178 * aL (S m0) + 53.
Theorem pinch_odd (a : N) (G : nat) X : cFz <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (skipn 2 (lTkA l'))) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp l') (map N.to_nat (lTkA l')) (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) (Z.to_N (Z.of_N a - cFz))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. destruct real_next as (HS' & HN' & HL' & HNA').
  pose proof HR as (HS & HN & HL & HNA). pose proof HS as (HKA & HKB & MA & MB & _).
  pose proof (tA_lb m0 l Hm HN HL) as HtA. pose proof lock_odd as HLk.
  assert (HF0 : 0 <= F * F) by nia.
  assert (Hm' : (1 <= S m0)%nat) by lia.
  pose proof (lev_Q (S m0) l' ltac:(first [exact Hm' | exact HN' | exact HL']) ltac:(first [exact HL' | exact HN'])) as EQ. cbn [lp nextO] in EQ.
  destruct (lev_U (S m0) l' Hm' HN' HL') as (EU1 & EU0 & EKd). cbn [lp nextO] in EU1, EU0, EKd.
  destruct (lev_Gs (S m0) l' Hm' HN' HL') as (HGs & EGs). cbn [lp nextO] in HGs, EGs.
  pose proof (lev_Lp (S m0) l' Hm' HN' HL') as HLp. cbn [lp nextO] in HLp.
  pose proof (lev_pa (S m0) l' Hm' HN' HL') as Pa. cbn [lp nextO] in Pa.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (lvK m0 p Ep) as EK. apply Z.eqb_eq in EK. rewrite Uo_eq, Kt_eq in EK.
  replace (4 * p + 11 - 1)%nat with p' in EK by lia.
  pose proof (lvU m0 p Ep) as HzA. apply Z.leb_le in HzA. rewrite Uo_eq in HzA.
  replace (4 * p + 11)%nat with (pk (S (S m0))) in HzA by lia.
  destruct (level_closed (S m0)) as (_ & _ & _ & HAe & HBe & _). cbv zeta in HAe, HBe.
  assert (EP : (pk (S (S m0)) - 1 = p')%nat) by lia.
  set (e := Z.of_N (a + 2) - tAz l + eAz (S m0)).
  assert (Htp3 : (3 <= Z.to_N (tpz (S m0) l))%N) by (unfold tpz, eBz, eAz, aL; lia).
  assert (HtA3 : (3 <= Z.to_N (tAz l))%N) by lia.
  assert (HK1 : Forall (le 2%nat) K1) by (apply K1_ge2; exact HKA).
  assert (PA : PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (Z.to_N (tAz l)) (eAk (S (S m0)))).
  { pose proof (preI_odd (tAz l) HtA) as H. replace (tAz l - tAz l + eAz (S m0)) with (eAk (S (S m0))) in H by (rewrite HAe; unfold eAz, aL; lia).
    exact H. }
  assert (LBA : Z.of_N (Z.to_N (tpz (S m0) l)) - Z.of_N (Z.to_N (tAz l)) = eBk (S (S m0)) - eAk (S (S m0))).
  { rewrite HAe, HBe. unfold tpz, eBz, eAz, aL in *. lia. }
  assert (PT : PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (a + 2) e).
  { pose proof (preI_odd (Z.of_N (a + 2)) ltac:(unfold cFz, eAz in *; (clear - EGs Ha HtA HtA3 Htp3 Pa;lia))) as H. rewrite N2Z.id in H. exact H. }
  pose proof (pinch_gap (S m0) K1 (Z.to_N (tpz (S m0) l)) (Z.to_N (tAz l)) HK1 Htp3 HtA3 PA LBA HzA HGs a e G X PT) as R.
  rewrite EP in R.
  specialize (R ltac:(unfold e, cFz, eAz in *; lia) ltac:(unfold e, cFz, eAz in *; lia) HX).
  assert (ED : map N.to_nat (deb p c gA gB (kOf l)) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 (S kk)))).
  { rewrite Ekk. destruct HN as (Hp & HgA & HgB & HCs). apply (deb_dstk p c gA gB Hp HgA HgB HCs). apply kStop_affL. }
  assert (EK1 : map N.to_nat (skipn 2 (lTkA l')) = K1).
  { cbn [lTkA nextO]. unfold nTkAo. cbn [app skipn]. unfold K1n. rewrite map_app, ED. reflexivity. }
  assert (EKA : map N.to_nat (lTkA l') = [2%nat; N.to_nat (Z.to_N (tpz (S m0) l))] ++ K1).
  { cbn [lTkA nextO]. unfold nTkAo. cbn [app map]. unfold K1n. rewrite map_app, ED. reflexivity. }
  rewrite EK1, EKA. cbn [lp nextO].
  replace (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) with (N.of_nat (GsP (S m0))) by (rewrite <- EGs, <- nat_N_Z, N2Z.id; reflexivity).
  replace (Z.to_N (Z.of_N a - cFz)) with (Z.to_N (e - Kturn p' - Kd p')) by (unfold e, cFz, eAz; (clear - EK EKd EQ EU0 Ep HtA3 Htp3;lia)).
  exact R.
Qed.
End Odd.
End lin3e84_odd.

Module lin3e74_c0.
Import lin3r_rules lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e29_chain lin3e56_memo lin3e65_const lin3e65_lock lin3e69_lci
 lin3e69_easy lin3e69_seq lin3e69_stop lin3e22_stop lin3e71_step lin3e74_cyc lin3e74_ctr.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section C0.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Local Notation HNl := (HNl m0 l HR).
Local Notation HLl := (HLl m0 l HR).
Lemma x0_val : Z.of_N x0 = 76 + 160 * a.
Proof. pose proof (xs15 m0 l Hm HNl HLl 0) as E. change (16 ^ Z.of_nat 0) with 1 in E. unfold lin3e23_end.x0N. lia. Qed.
Lemma EV0_15 : 15 * EvEK p x0 = 4096 * Q - 480 * (P4 * (76 + 160 * a)) - 76.
Proof.
  change (EvEK p x0) with (EvEOf p x0). rewrite EvEOf_15, N2Z.inj_add, N2Z.inj_mul, lin3e29_chain.p4_Z, x0_val.
  change (Z.of_N 2) with 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite (Q_P4 m0 l Hm HNl HLl). ring.
Qed.
Lemma G0_val : lin3e23_end.G0Z p K kap = 6 * L - 298 * a - 122.
Proof.
  destruct (EvF_lv m0 l Hm HNl HLl) as [EE _]. pose proof (lev_L4 m0 l Hm HNl HLl) as L4.
  unfold lin3e23_end.G0Z. rewrite EE, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z, x0_val.
  change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. lia.
Qed.
Definition Good0 (Fb : N) : Prop := (4100 <= Fb)%N /\ EvEK p x0 + 6 * Z.of_nat p + 20 <= Z.of_N Fb.
Lemma a_small : 1024 * (3 * a + 1) <= 3 * L + 1 /\ 5 <= a.
Proof.
  pose proof (kOf_ge2 m0 l Hm HNl HLl) as K2. pose proof (pb m0 l Hm HNl HLl 0 ltac:(lia)) as PB.
  change (16 ^ Z.of_nat 0) with 1 in PB. pose proof (lev_am m0 l Hm HNl HLl). lia.
Qed.
Lemma EV0_bd : 240 * Q <= EvEK p x0 /\ EvEK p x0 - EvEK p (xqN kap 0) = 32 * (P4 * (828 + 1440 * a)).
Proof.
  pose proof EV0_15 as E0. pose proof (EV15 m0 l Hm HNl HLl 0) as E1. pose proof (xz15 m0 l Hm HNl HLl 0) as X1.
  change (16 ^ Z.of_nat 0) with 1 in X1. cbv beta in E1.
  destruct a_small as [AS A5]. pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_P4 m0 l Hm HNl HLl) as QP.
  assert (EX : xZ p c K gA gB 0 = 904 + 1600 * a) by lia. rewrite EX in E1.
  assert (M : 0 <= P4 * (76 + 160 * a) /\ P4 * (76 + 160 * a) <= P4 * P4) by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg_l; lia]).
  replace (P4 * (904 + 1600 * a)) with (P4 * (76 + 160 * a) + P4 * (828 + 1440 * a)) in E1 by ring.
  rewrite <- QP in M.
  set (u := P4 * (76 + 160 * a)) in *. set (w := P4 * (828 + 1440 * a)) in *. set (qq := Q) in *.
  set (e0 := EvEK p x0) in *. set (e1 := EvEK p (xqN kap 0)) in *. assert (1000000 <= qq) by (pose proof (Q_big m0 l Hm HNl HLl); unfold qq; lia).
  clearbody u w qq e0 e1. lia.
Qed.
Lemma Fb1_val : lin3e23_end.Fb1Z p c K kap gA gB = EvEK p x0 - 24 * L + 15 * Z.of_nat p - 530 * a - 60.
Proof.
  destruct (levC m0 l Hm HNl HLl) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HNl HLl 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  destruct HLl as (_ & EgB & _). pose proof a_small as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  unfold lin3e23_end.Fb1Z, lin3e23_end.y0Z, lin3e23_end.n0Z, lin3e23_end.dBZ.
  rewrite (aK_val m0 l Hm HNl HLl), G0_val, Z2N.id by lia. rewrite EUB, ECA, EKd, EWA. unfold gBk in EgB. lia.
Qed.
Theorem c0_real NB0 Fb0 : NB0 <= Q -> Good0 Fb0 -> lin3e23_end.c0B p c K kap gA gB (lNA l) NB0 Fb0 = true.
Proof.
  intros HNB [HF1 HF2].
  destruct (levC m0 l Hm HNl HLl) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HNl HLl 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  destruct HLl as (_ & EgB & _). pose proof a_small as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  pose proof (lev_L4 m0 l Hm HNl HLl) as L4. destruct EV0_bd as [EB _].
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  unfold lin3e23_end.c0B, lin3e23_end.y0Z, lin3e23_end.n0Z, lin3e23_end.dBZ, gdZ.
  rewrite (aK_val m0 l Hm HNl HLl), (gK_val m0 l Hm HNl HLl), G0_val, Z2N.id by lia. rewrite EUB, ECA, EKd, EWA, EWB in *. rewrite <- L4. unfold gBk in EgB.
  set (e0 := EvEK p x0) in *. set (qq := Q) in *. set (pp := P4) in *. set (za := zAi 0) in *. set (na := lNA l) in *. set (gb := gB) in *.
  clearbody e0 qq pp za na gb.
  repeat (apply andb_true_intro; split); first [apply Z.leb_le | apply N.leb_le]; lia.
Qed.
Lemma good0_1 : Good m0 l 0 (Z.to_N (lin3e23_end.Fb1Z p c K kap gA gB)).
Proof.
  unfold Good. cbv beta. rewrite Fb1_val. destruct EV0_bd as [EB ED].
  pose proof a_small as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  assert (M : P4 * 828 <= P4 * (828 + 1440 * a)) by (apply Z.mul_le_mono_nonneg_l; lia).
  set (w := P4 * (828 + 1440 * a)) in *. set (e0 := EvEK p x0) in *. set (e1 := EvEK p (xqN kap 0)) in *. set (qq := Q) in *. set (pp := P4) in *.
  clearbody w e0 e1 qq pp. split; [|rewrite Z2N.id]; lia.
Qed.
Theorem start_SA jw j0 Fb0 R : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Z.of_N (lgSB l) <= Q -> Fin R -> Good0 Fb0 ->
  lin3e23_end.Start p KAc (Z.to_N (lin3e23_end.G0Z p K kap)) Fb0 R -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N (lin3e23_end.Fb1Z p c K kap gA gB)) (lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gK p K x0 Fb0)) *> R).
Proof.
  intros HW HSB HF HG. pose proof (lev_pa m0 l Hm HNl HLl) as Pa. pose proof (lev_am m0 l Hm HNl HLl) as Am.
  destruct HR as ((HKA & HKB & MA & _ & MB0) & HN & HL & HNA). destruct HN as (Hp & HgA & HgB & HC).
  refine (lin3e25_body.start_okF p c K kap gA gB (lNA l) Hp HgA HgB HC (kOK_KfL p Hp) (Z.of_N (lgSB l)) KAc KBc (m0 + 5)%nat jw j0 Fb0 R HF HKA HKB MA
           (MB0 _ _) HW ltac:(lia) ltac:(lia) (c0_real _ Fb0 HSB HG)). lia.
Qed.
Lemma Fin_R1 Fb0 R : Fin R -> Fin (lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gK p K x0 Fb0)) *> R).
Proof. intro HF. apply Fin_app, Fin_pow, HF. Qed.
End C0.
End lin3e74_c0.
