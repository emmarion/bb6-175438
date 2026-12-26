From L3 Require lin3d23_casc lin3d39_inst lin3e0_fastphi lin3e19_can lin3e1b_fastphi2 lin3e55_chk lin3e9_inst lin3m2_rcfg lin3s2_train lin3s6_kd.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d16_seeds lin3d25_window lin3e16_child lin3e19_cert lin3s7_blk lin3e15_psi lin3e69_lci lin3e69_seq lin3e35_kap lin3e35_cst lin3m3_reent.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma blkN_lowB j : blkN (S (S j)) (N.of_nat j) = repeat pD j ++ [pDp; pB].
Proof.
  induction j as [|j IH]; [reflexivity|]. pose proof (LpN_lin (S (S j))).
  rewrite blkN_D by lia. replace (N.of_nat (S j) - 1) with (N.of_nat j) by lia. rewrite IH. reflexivity.
Qed.
Lemma fresh_word2 k n : (2 <= k)%nat -> N.of_nat n + 2 = 46 * LpN k + 16 ->
  blkN n (LpN n - 3) = repeat pA (n - (k + 3)) ++ [pC; pD; pB] ++ repeat pD (k - 2) ++ [pDp; pB].
Proof.
  intros Hk E. pose proof (LpN_lin k) as Hl. set (r := (n - (k + 3))%nat).
  assert (En : n = (r + S (S (S k)))%nat) by (unfold r; lia). rewrite En.
  rewrite lin3e9_inst.blk_tops by (try rewrite !LpN_S; lia). f_equal.
  rewrite (blkN_C (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_D (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_B k) by (rewrite !LpN_S; lia).
  cbn [app]. do 3 f_equal. rewrite !LpN_S.
  destruct k as [|[|k']]; [lia|lia|].
  match goal with |- blkN (S (S k')) ?x = _ => replace x with (N.of_nat k') by lia end.
  replace (S (S k') - 2)%nat with k' by lia. apply blkN_lowB.
Qed.
Lemma kap3_p2 k n : (2 <= k)%nat -> N.of_nat n + 2 = 46 * LpN k + 16 -> kapG 3 n = N.of_nat n + 2.
Proof.
  intros Hk E. unfold kapG. rewrite (fresh_word2 k n Hk E).
  rewrite lin3e9_inst.cellsW_repA, !lin3s7_blk.cellsW_app, lin3s7_blk.cellsW_rep. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl].
  pose proof (LpN_lin k). lia.
Qed.
Local Open Scope Z_scope.
Lemma Ev_fresh2 k n : (2 <= k)%nat -> (N.of_nat n + 2 = 46 * LpN k + 16)%N ->
  Ev (blkN n (LpN n - 3)) = 4 ^ Z.of_nat (S n) - 46 * 4 ^ Z.of_nat (S k) - 8.
Proof.
  intros Hk E. rewrite (fresh_word2 k n Hk E). pose proof (LpN_lin k) as Hl.
  set (r := (n - (k + 3))%nat). destruct k as [|[|k']]; [lia|lia|]. replace (S (S k') - 2)%nat with k' by lia.
  replace (repeat pA r ++ [pC; pD; pB] ++ repeat pD k' ++ [pDp; pB]) with ((repeat pA r ++ [pC; pD; pB] ++ repeat pD k') ++ [pDp; pB])
    by (rewrite <- !app_assoc; reflexivity).
  rewrite Ev_app by (apply NF_app; split; [apply NF_repA'|]; apply NF_app; split; [repeat constructor | apply lin3e19_can.NF_repD]).
  change (Ev [pDp; pB]) with (-8). rewrite !Tv_app, lin3e19_can.Tv_repD. change (Tv [pC; pD; pB]) with 72%N.
  rewrite !length_app, !repeat_length. cbn [length].
  pose proof (Tv_repA r) as ER.
  assert (ER' : Z.of_N (Tv (repeat pA r)) = 4 * 4 ^ Z.of_nat r - 4).
  { apply (f_equal Z.of_N) in ER. rewrite N2Z.inj_add, N2Z.inj_pow, nat_N_Z, Nat2Z.inj_succ, Z.pow_succ_r in ER by lia. lia. }
  rewrite !N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z, ER'. change (Z.of_N 4) with 4. change (Z.of_N 72) with 72. change (Z.of_N 0) with 0.
  replace (Z.of_nat (S n)) with (Z.of_nat r + Z.of_nat k' + 6) by (unfold r; lia).
  replace (Z.of_nat (3 + k')) with (Z.of_nat k' + 3) by lia. replace (Z.of_nat (S (S (S k')))) with (Z.of_nat k' + 3) by lia.
  rewrite !Z.pow_add_r by lia. change (Z.of_nat 2) with 2. change (4 ^ 2) with 16. change (4 ^ 3) with 64. change (4 ^ 6) with 4096. ring.
Qed.
Theorem statsE m0 p : (2 <= m0)%nat -> S p = pk (S m0) ->
  k1 (p - 1) = Z.of_nat p /\ k3 (p - 1) = Z.of_nat p - 2 /\ k1 p = Z.of_nat p + 2 /\ k3 p = Z.of_nat p /\
  k1 (S p) = Z.of_nat p /\ k3 (S p) = Z.of_nat p + 2 /\ k1 (S (S p)) = Z.of_nat p + 2 /\ k3 (S (S p)) = Z.of_nat p + 4 /\
  k1 (2 * p + 4) = 2 * Z.of_nat p + 4 /\ k3 (2 * p + 4) = 2 * Z.of_nat p + 6 /\ k1 (2 * p + 5) = 2 * Z.of_nat p + 6 /\
  debc (2 * p + 4) = 4%nat /\
  Ev (blkN (S (S p)) (LpN (S (S p)) - 3)) = 4 ^ Z.of_nat (p + 3) - 46 * 4 ^ Z.of_nat (S m0) - 8.
Proof.
  intros Hm E. destruct (stats m0 p E) as (A & B & C & _ & F & G). destruct (stats2 m0 p ltac:(lia) E) as (A2 & B2 & _).
  cbn [pk] in E. pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
  assert (Ep : (N.of_nat p = 46 * LpN m0 + 12)%N) by lia.
  unfold k1, k3. rewrite A, B, C, F, A2, B2.
  rewrite (kapP_fam m0 1 (p - 1) 3) by lia. rewrite tail3 by lia.
  rewrite (kapP_fam m0 3 (p - 1) 1) by lia. rewrite tail1 by lia.
  rewrite (kapP_fam m0 1 (S (S p)) 0) by lia. rewrite lin3e35_kap.tail0.
  rewrite (kap3_p2 m0 (S (S p))) by lia.
  rewrite (kapE_fam m0 1 (2 * p + 4) 1) by lia. rewrite tail1 by lia.
  rewrite (Ev_fresh2 m0 (S (S p))) by lia.
  replace (Z.of_nat (S (S (S p)))) with (Z.of_nat (p + 3)) by lia.
  repeat split; lia.
Qed.
Lemma SWN_k1 n : Z.of_nat (SWN n) = k1 n.
Proof. rewrite SWN_eq. apply SW_k1. Qed.
Lemma SWF_k1 n : Z.of_nat (lin3m2_rcfg.SWF n) = k1 n.
Proof. rewrite lin3m2_rcfg.SWF_eq. apply SW_k1. Qed.
Lemma UoN_k n : (1 <= n)%nat -> UoN n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. intro H. exact (UoN_gen n H). Qed.
Lemma c1N_k P : lin3d39_inst.c1N P = 2 * Z.of_nat P + k1 P + 4.
Proof. unfold lin3d39_inst.c1N. rewrite SWN_k1. reflexivity. Qed.
Lemma c1F_k P : lin3m2_rcfg.c1F P = 2 * Z.of_nat P + k1 P + 4.
Proof. unfold lin3m2_rcfg.c1F. change (dsum (dg (blkFast P (LpN P - 1)))) with (lin3m2_rcfg.SWF P). rewrite SWF_k1. reflexivity. Qed.
Lemma betaN_k P : lin3d39_inst.betaN P = k1 (S P) - 4 * k1 P - 6 * Z.of_nat P - 6.
Proof. unfold lin3d39_inst.betaN. rewrite !c1N_k. lia. Qed.
Lemma cAN_k P : lin3d39_inst.cAN P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. unfold lin3d39_inst.cAN, dN. rewrite betaN_k, !SWN_k1. lia. Qed.
Lemma TN_k P : TN P = 2 * Z.of_nat P + 2 + k1 P.
Proof. unfold TN. rewrite SWN_k1. lia. Qed.
Lemma pw2_k n : lin3s2_train.pw2 n = 6 * LN_ n + 2.
Proof. unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. apply pow_L. Qed.
Lemma KturnF_k n : lin3m2_rcfg.KturnF n = 6 * LN_ n - k1 (S n) + k1 n.
Proof. unfold lin3m2_rcfg.KturnF. rewrite Z.shiftl_1_l, pow_L, !SWF_k1. unfold LN_. lia. Qed.
Lemma KdC_k n : (1 <= n)%nat -> lin3s6_kd.KdC n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. intro H. exact (KdC_gen n H). Qed.
Lemma FcN_k Q : (1 <= Q)%nat -> FcN Q = - 12 * Z.of_nat Q - 17 - 4 * k1 Q.
Proof. intro H. rewrite (FcN_eq Q H), F_closed. unfold e. rewrite SW_k1. lia. Qed.
Lemma LpF_Z n : Z.of_N (lin3e0_fastphi.LpF n) = LN_ n.
Proof. rewrite lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma rlFresh_k Q : (1 <= Q)%nat ->
  Z.of_nat (lin3b1_jump.rl (enc (lin3e1b_fastphi2.phiONW2 Q (2 * lin3e0_fastphi.LpF Q - 2)))) = 6 * Z.of_nat Q + 11 + k3 Q.
Proof.
  intro H. rewrite (phiONW2_fresh Q H). pose proof (cO_gen Q H) as E. unfold lin3e16_child.cO in E.
  rewrite lin3d23_casc.s0N_eq, lin3d23_casc.phiON_eq in E. exact E.
Qed.
Lemma mRzF_k p e : (1 <= p)%nat ->
  lin3e55_chk.mRzF p e = 6 * LN_ p - 30 * Z.of_nat p - 61 - 15 * k1 (S p) - 15 * e.
Proof.
  intro Hp. unfold lin3e55_chk.mRzF, mReN, cstepN.
  rewrite (rlFresh_k (S p) ltac:(lia)), (UoN_k (S p) ltac:(lia)), betaN_k, (FcN_k (S (S p)) ltac:(lia)).
  rewrite N2Z.inj_mul, LpF_Z, tlen_t1, LN_S. change (Z.of_N 6) with 6. change (Z.of_nat 1) with 1.
  rewrite !Nat2Z.inj_succ. lia.
Qed.
