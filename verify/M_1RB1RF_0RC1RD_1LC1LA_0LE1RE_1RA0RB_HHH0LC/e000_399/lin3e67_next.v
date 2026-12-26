From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_frame lin3d18_comp lin3d18_lock lin3d20_eA lin3d24_leftend lin3d25_comp lin3d26_debris lin3d26_hand lin3d27_death lin3d36_late lin3d38_level0 lin3d44_partial lin3e19_cert lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e29_chain lin3e29_m3 lin3e31_cert lin3e57_ev lin3e57_fun lin3e65_tail lin3e65_use lin3e65_const lin3e65_tp lin3e67_pre.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Next.
Variables (p : nat) (c : cst) (K : lev) (gA0 gB0 NA NB : Z) (k : nat) (KAc KBc : list nat) (m : nat).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Hypothesis Haff : affL p c (S k) (gA0 - cUA c) (gB0 - cUB c) = true.
Hypothesis Hk1 : (1 <= k)%nat.
Hypothesis HKA : Forall (le 2%nat) KAc.
Hypothesis HKB : Forall (le 2%nat) KBc.
Hypothesis MA : MemoAf p KAc KBc (Z.to_nat gA0) (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc (Z.to_nat gA0) (Z.to_nat gB0) (Z.to_nat NB).
Hypothesis EQ : (4 * p + 11 = pk (S m))%nat.
Variables (k0 jw1 jw j0 j1 j2 kr k0c j : nat) (h1 r1 : N) (k2 : nat) (tp tA : N).
Hypothesis PB : prefB p c K gA0 gB0 NA NB k k0 jw1 jw tp = true.
Hypothesis PA : prefB p c K gA0 gB0 NA NB k k0 jw1 jw tA = true.
Hypothesis HS : lin3e29_chain.stopB p j0 j1 j2 K (GsL p c gA0 gB0 k) (Fb2L p c K gA0 gB0 k) = true.
Hypothesis Hdeb : debB (2 * p + 4) = true.
Hypothesis HY0 : 0 <= YgL p c K gA0 gB0 k.
Hypothesis HF7 : (7 <= Fb2L p c K gA0 gB0 k)%N.
Hypothesis HCt : certF2B (2 * p + 4) (Z.to_N (YgL p c K gA0 gB0 k)) kr k0c j h1 r1 k2 = true.
Hypothesis RB : Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4
    <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N tp - 2)).
Hypothesis RB2 : Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N tp - 2)).
Hypothesis RA2 : Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N tA - 2)).
Hypothesis RA : Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4
    <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N tA - 2)).
Hypothesis LB : 15 * Z.of_N tp - tpF15 p c K gA0 gB0 k 0 = 15 * eBk (S m).
Hypothesis LA : 15 * Z.of_N tA - tpF15 p c K gA0 gB0 k 0 = 15 * eAk (S m).
Hypothesis LN : 15 * (Z.of_N tA - 6) = N15 p c K gA0 gB0 k.
Hypothesis HzA : 0 <= Uout (pk (S m)) + zAk m.
Hypothesis HzB : 0 <= gapB m.
Hypothesis HzB2 : gapB m <= 2 ^ muZ (pk (S m)).
Local Notation Q := (pk (S m)).
Local Notation p' := (pk (S m) - 1)%nat.
Local Notation gAn := (Z.to_nat gA0).
Local Notation gBn := (Z.to_nat gB0).
Definition K1n : list nat := dstk (map (mA p gAn gBn) (seq 0 (S k))) ++ KAc.
Definition KAn : list nat := [2%nat; N.to_nat tp] ++ K1n.
Definition KBn : list nat := [2%nat; tokB1 m; 2%nat; N.to_nat tA] ++ K1n.
Definition gAn' : nat := Z.to_nat (Uout Q + zAk m).
Definition gBn' : nat := Z.to_nat (gapB m).
Definition HBn : nat := S (mA p' gAn' gBn' 0).
Lemma Q_ge : (13 <= Q)%nat. Proof. apply pk_ge. Qed.
Lemma SpQ : S p' = Q. Proof. pose proof Q_ge. lia. Qed.
Lemma HBn_val : Z.of_nat HBn = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof.
  unfold HBn, mA. rewrite SpQ.
  assert (E : eA p' gAn' gBn' 0 = zAk m).
  { unfold eA. cbn [eAB fst]. unfold eA0. rewrite SpQ. unfold gAn'. lia. }
  rewrite E. pose proof (gSB_locked m) as G. unfold aL in G.
  assert (0 <= 2 ^ muZ Q) by (apply Z.pow_nonneg; lia).
  rewrite mmem_S; [lia|]. rewrite <- G. lia.
Qed.
Lemma hA_val : Z.of_nat (tokB1 m - 2) = Hblank Q (eAk (S m)) 1 gAn'.
Proof.
  pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  assert (H2 : (2 <= tokB1 m)%nat) by (unfold tokB1; lia).
  destruct (level_closed m) as (_ & _ & _ & HAe & _). cbv zeta in HAe.
  pose proof (cA_closed m) as HcA. unfold cA in HcA.
  unfold Hblank, gAn'. change (gterm 1) with 24. rewrite HAe. unfold zAk, aL in *. lia.
Qed.
Lemma K1_ge2 : Forall (le 2%nat) K1n.
Proof. unfold K1n. apply Forall_app. split; [apply dstk_ge2 | exact HKA]. Qed.
Lemma tp_ge3 : (3 <= tp)%N /\ (3 <= tA)%N.
Proof.
  split.
  - unfold prefB in PB. cbv zeta in PB. repeat (apply andb_prop in PB as [PB ?]). apply N.leb_le. assumption.
  - unfold prefB in PA. cbv zeta in PA. repeat (apply andb_prop in PA as [PA ?]). apply N.leb_le. assumption.
Qed.
Lemma child_t (t : N) (e : Z) (G : nat) X : prefB p c K gA0 gB0 NA NB k k0 jw1 jw t = true ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4 <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  15 * Z.of_N t - tpF15 p c K gA0 gB0 k 0 = 15 * e -> Fin X ->
  exists sf nf gf, (sf <= 2 * Lp Q)%nat /\ Z.of_nat gf = UO Q lin3t_round.t1 sf + e /\
    Z.of_nat nf + 3 * Z.of_nat sf = Z.of_N tA - 6 /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1n) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1n ++ KA)) nf (enc (phiO Q sf)) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros HP R1 R2 HL HX.
  destruct (pre_child p c K gA0 gB0 NA NB k KAc KBc k0 jw1 jw t j0 j1 j2 kr k0c j h1 r1 k2 G X
              Hp HgA HgB HC HK Haff Hk1 HKA HKB MA MB HP HX HS Hdeb HY0 HF7 HCt R1 R2)
    as (sf & nf & gf & HsL & EU & Eg & EN & Rn).
  rewrite EQ in HsL, Eg, Rn.
  exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [lia|]. split; [lia|].
  unfold K1n. rewrite <- app_assoc. exact Rn.
Qed.
Lemma runB_next (r : side) : Fin r ->
  Barr0 (retS KAn ([S0]^^HBn *> r)) -[tm]->+
  cfgR (ls 0inf (KBn ++ KA)) 2 (enc (phiO p' (fresh p'))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gBn' *> r).
Proof.
  intro Hr.
  destruct (child_t tp (eBk (S m)) HBn r PB RB RB2 LB Hr) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (level_closed m) as (_ & _ & _ & _ & HBe & _). cbv zeta in HBe.
  pose proof HBn_val as EH.
  pose proof (tailB_run m (N.of_nat sf) (N.of_nat nf) (N.of_nat gf) (N.of_nat HBn) (ls 0inf (K1n ++ KA)) r
                (LateComp_all (S m) ltac:(lia)) ltac:(rewrite Nat2N.id; exact HsL)
                ltac:(rewrite Nat2N.id; lia) ltac:(lia)) as R2.
  rewrite !Nat2N.id in R2.
  assert (ET : tokB3 (N.of_nat sf) (N.of_nat nf) = N.to_nat tA) by (unfold tokB3; lia).
  rewrite ET in R2.
  change (ls 0inf (KBn ++ KA)) with (ls 0inf ((2%nat :: tokB1 m :: (2%nat :: N.to_nat tA :: K1n)) ++ KA)).
  rewrite (ls_two 0inf 2 (tokB1 m) (2%nat :: N.to_nat tA :: K1n) KA).
  rewrite (ls_two 0inf 2 (N.to_nat tA) K1n KA).
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma runA_next (r : side) : Fin r ->
  Barr0 (retS KBn r) -[tm]->+
  cfgR (ls 0inf (KAn ++ KA)) 2 (enc (phiO Q (fresh Q))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gAn' *> mk6 *> r).
Proof.
  intro Hr.
  assert (HX : Fin (mk6 *> r)) by (apply Fin_app; exact Hr).
  change (retS KBn r) with (retS (2%nat :: tokB1 m :: ([2%nat; N.to_nat tA] ++ K1n)) r).
  rewrite retS_two.
  destruct (child_t tA (eAk (S m)) (tokB1 m - 2) (mk6 *> r) PA RA RA2 LA HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (sA_range (S m)) as [S1 S2]. destruct (U_eA (S m)) as [U1 U2].
  destruct (regimes (S m)) as (HT & _).
  pose proof Q_ge as HQ.
  destruct (child_comp1 Q (eAk (S m)) sf nf (sA (S m)) gf (tokB1 m - 2) gAn' (ls 0inf (K1n ++ KA)) (mk6 *> r)
              ltac:(lia) HsL HT (eA_mod4 (S m)) ltac:(lia) U1 ltac:(lia) (C1_at_sA (S m)) Eg hA_val) as (mm & Hm & R2).
  rewrite (Vreg_lin Q nf sf HsL) in Hm.
  assert (ES : Sc Q = eAk (S m) - dk (S m)) by (unfold eAk; lia).
  assert (EF : Fc Q = eBk (S m) + 3 * eAk (S m) - 24 - dk (S m)) by (unfold eBk; lia).
  assert (Etok : (3 + mm)%nat = N.to_nat tp).
  { rewrite ES, EF in Hm. clear - Hm EN LB LA. lia. }
  rewrite Etok in R2.
  change (ls 0inf (KAn ++ KA)) with (ls 0inf ((2%nat :: N.to_nat tp :: K1n) ++ KA)).
  rewrite (ls_two 0inf 2 (N.to_nat tp) K1n KA).
  eapply progress_trans; [exact R1 | exact R2].
Qed.
Lemma KAn_ge2 : Forall (le 2%nat) KAn.
Proof.
  destruct tp_ge3 as [T1 _]. unfold KAn. cbn [app].
  apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact K1_ge2.
Qed.
Lemma KBn_ge2 : Forall (le 2%nat) KBn.
Proof.
  destruct tp_ge3 as [_ T2]. unfold KBn. cbn [app].
  apply Forall_cons; [apply le_n|]. apply Forall_cons; [unfold tokB1; lia|].
  apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact K1_ge2.
Qed.
Theorem memoB_next NBx : MemoBf p' KAn KBn gAn' gBn' NBx.
Proof.
  intros n v Hv _. apply progress_evstep. fold HBn.
  exact (runB_next (mk6 *> [S0]^^n *> v) (Fin_app mk6 _ (Fin_pow n v Hv))).
Qed.
Theorem memoA_next NAx : MemoAf p' KAn KBn gAn' NAx.
Proof.
  intros n v Hv _. apply progress_evstep. rewrite SpQ.
  exact (runA_next ([S0]^^n *> v) (Fin_pow n v Hv)).
Qed.
Theorem memoB0_next NB0 : (HBn <= NB0)%nat -> MemoB0f p' KAn KBn gAn' gBn' NB0.
Proof.
  intros HN n v Hv Hn. apply progress_evstep. fold HBn.
  pose proof (runB_next ([S0]^^(n - HBn) *> v) (Fin_pow _ v Hv)) as R.
  assert (E : forall a b, [S0]^^a *> [S0]^^b *> v = [S0]^^(a + b) *> v)
    by (intros a b; rewrite lpow_add, Str_app_assoc; reflexivity).
  rewrite !E in R.
  assert (HgH : (gBn' <= HBn)%nat).
  { pose proof HBn_val as EH. unfold gBn'.
    pose proof HzB2. lia. }
  replace (HBn + (n - HBn))%nat with n in R by lia.
  replace (gBn' + (n - HBn))%nat with (n - (HBn - gBn'))%nat in R by lia.
  exact R.
Qed.
Theorem memo_next :
  Forall (le 2%nat) KAn /\ Forall (le 2%nat) KBn /\
  (forall NAx, MemoAf p' KAn KBn gAn' NAx) /\ (forall NBx, MemoBf p' KAn KBn gAn' gBn' NBx) /\
  (forall NB0, (HBn <= NB0)%nat -> MemoB0f p' KAn KBn gAn' gBn' NB0) /\
  Z.of_nat HBn = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof using All.
  split; [exact KAn_ge2|]. split; [exact KBn_ge2|]. split; [exact memoA_next|]. split; [exact memoB_next|].
  split; [exact memoB0_next | exact HBn_val].
Qed.
End Next.
