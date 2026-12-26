From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_frame lin3d18_comp lin3d18_lock lin3d20_eA lin3d24_leftend lin3d25_comp lin3d26_hand lin3d36_late lin3d38_level0 lin3d44_partial lin3e23_body lin3e23_seq lin3e25_body lin3e57_ev lin3e57_fun lin3e65_tail lin3e65_use lin3e65_const lin3e67_pre lin3e67_next.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Hypothesis HzB : 0 <= gapB m.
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
