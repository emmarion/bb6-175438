From L3 Require lin3b2_fast lin3d39_inst lin3e17_law lin3e1b_fastphi2 lin3e21_pass lin3e9_unit lin3m2_rcfg lin3s13_konst lin3s2_train lin3s5_child lin3s6_kd lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3d16_seeds lin3e16_child lin3e19_cert lin3s7_blk lin3e23_seq lin3e56_memo lin3e63_step lin3e35_cst lin3e69_lci lin3d25_window lin3e0_fastphi lin3m3_reent lin3e55_off lin3e55_chk lin3e70_chk lin3e70_alg lin3e70_step.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
