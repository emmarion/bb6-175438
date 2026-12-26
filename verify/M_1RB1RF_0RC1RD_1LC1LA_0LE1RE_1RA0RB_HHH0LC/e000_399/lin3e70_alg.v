From L3 Require lin3d39_inst lin3e16_chk lin3m2_rcfg lin3m3_ovf lin3s2_train lin3s7_blk.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3d25_window lin3e16_child lin3e19_cert lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e23_seq lin3e55_off lin3e55_chk lin3e65_child lin3e70_child lin3e70_chk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
