From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_child lin3d32_climb lin3d44_partial lin3s2_train lin3s3_ret lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend lin3d38_level0 lin3m2_ahalf lin3e22_fam.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Fixpoint retS (K : list nat) (v : side) : side :=
  match K with [] => v | t :: K' => retS K' ([S0]^^(t - 2) *> [S1;S1;S1] *> v) end.
Lemma retS_app A : forall B v, retS (A ++ B) v = retS B (retS A v).
Proof. induction A as [|t A IH]; intros B v; [reflexivity|]. cbn [app retS]. apply IH. Qed.
Lemma startsPO_wstep t W : lin3w_wipe.startsPO' (wstep t W) = true.
Proof. unfold wstep. destruct (t - 2); reflexivity. Qed.
Lemma retS_fw K : forall W r, Forall (le 2) K -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 (lin3w_episodes.fw K W)) r = retS K (rs (tl0 W) r).
Proof.
  induction K as [|t K IH]; intros W r HF HW; [reflexivity|].
  inversion HF as [|x y Ht HF']; subst.
  change (lin3w_episodes.fw (t :: K) W) with (lin3w_episodes.fw K (wstep t W)).
  rewrite IH by (try assumption; apply startsPO_wstep).
  rewrite lin3s3_ret.rs_tl0_wstep by assumption. reflexivity.
Qed.
Fixpoint gtr (Ms : list nat) (v : side) : side :=
  match Ms with [] => v | m :: Ms' => [S0]^^(S m) *> mk6 *> gtr Ms' v end.
Lemma retS_dstk Ms : forall v, retS (dstk Ms) v = gtr Ms v.
Proof.
  induction Ms as [|m Ms IH]; intro v; [reflexivity|].
  cbn [dstk]. rewrite retS_app, IH. cbn [retS gtr]. replace (3 + m - 2) with (S m) by lia. reflexivity.
Qed.
Lemma gtr_train Ms : forall g v, mk6 *> gtr Ms ([S0]^^g *> v) = trainR (map S Ms ++ [g]) v.
Proof. induction Ms as [|m Ms IH]; intros g v; [reflexivity|]. cbn [gtr map app trainR]. rewrite IH. reflexivity. Qed.
Lemma ret_run K W X : Forall (le 2) K -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr 0inf (K ++ KA) W X -[tm]->+ Barr0 (retS K (rs (tl0 W) X)).
Proof. intros HK HW. rewrite <- retS_fw by assumption. exact (leftend_ret_frame K W X HK HW). Qed.
Lemma rs_tl0_rep n X : rs (tl0 (repeat Tp (S n))) X = [S0]^^n *> X.
Proof. cbn [repeat tl0]. pose proof (rs_repP n [] X) as E. rewrite app_nil_r in E. exact E. Qed.
Section Walk.
Variable Q : nat.
Hypothesis HQ : 1 <= Q.
Definition mOK (e : Z) (H : nat) : Prop :=
  (e <= - Tthr Q)%Z /\ Z.even e = true /\ (0 <= Uout Q + e)%Z /\ (0 <= stepm Q e H + Uout Q)%Z.
Fixpoint wOK (e : Z) (Hs : list nat) : Prop :=
  match Hs with [] => True | H :: Hs' => mOK e H /\ wOK (stepm Q e H) Hs' end.
Fixpoint wEnd (e : Z) (Hs : list nat) : Z := match Hs with [] => e | H :: Hs' => wEnd (stepm Q e H) Hs' end.
Fixpoint wMs (e : Z) (Hs : list nat) : list nat :=
  match Hs with [] => [] | H :: Hs' => lin3s2_train.mmem Q e :: wMs (stepm Q e H) Hs' end.
Lemma walk_run Hs : forall e l0 r, wOK e Hs ->
  cfgR l0 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + e)) *> trainR Hs r) -[tm]->*
  cfgR (ls l0 (dstk (wMs e Hs))) 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + wEnd e Hs)) *> r).
Proof.
  induction Hs as [|H Hs IH]; intros e l0 r HO; [apply evstep_refl|].
  destruct HO as ((H1 & H2 & H3 & H4) & HO').
  cbn [trainR wMs wEnd]. eapply evstep_trans.
  - apply progress_evstep. exact (lin3s2_train.comp1 Q l0 e H (trainR Hs r) HQ H1 H2 H3 H4).
  - cbn [dstk]. rewrite ls_app'. apply IH. exact HO'.
Qed.
Variables (e : nat -> Z) (H : nat -> nat).
Hypothesis He : forall i, e (S i) = stepm Q (e i) (H i).
Lemma wEnd_seq n : forall k T, wEnd (e k) (map H (seq k n) ++ T) = wEnd (e (k + n)) T.
Proof.
  induction n as [|n IH]; intros k T; [rewrite Nat.add_0_r; reflexivity|].
  cbn [seq map app wEnd]. rewrite <- He, IH. replace (k + S n) with (S k + n) by lia. reflexivity.
Qed.
Lemma wMs_seq n : forall k T,
  wMs (e k) (map H (seq k n) ++ T) = map (fun i => lin3s2_train.mmem Q (e i)) (seq k n) ++ wMs (e (k + n)) T.
Proof.
  induction n as [|n IH]; intros k T; [rewrite Nat.add_0_r; reflexivity|].
  cbn [seq map app wMs]. rewrite <- He, IH. replace (k + S n) with (S k + n) by lia. reflexivity.
Qed.
Lemma wOK_seq n : forall k T, (forall i, k <= i < k + n -> mOK (e i) (H i)) -> wOK (e (k + n)) T ->
  wOK (e k) (map H (seq k n) ++ T).
Proof.
  induction n as [|n IH]; intros k T HA HT; [rewrite Nat.add_0_r in HT; exact HT|].
  cbn [seq map app wOK]. split; [apply HA; lia|]. rewrite <- He. apply IH.
  - intros i Hi. apply HA. lia.
  - replace (S k + n) with (k + S n) by lia. exact HT.
Qed.
End Walk.
Lemma death_tail q Y : trainR (map S (Mdeath q 2)) (mk6 *> [S0]^^6 *> Y) = trainR (lin3d32_climb.hc q) Y.
Proof.
  induction q as [|q IH]; [reflexivity|].
  rewrite lin3d31_child.Mdeath_cons. change (lin3d32_climb.hc (S q)) with (6 * Lp (S q) :: lin3d32_climb.hc q).
  cbn [map trainR]. rewrite IH. f_equal. f_equal. f_equal. cbn [Lp]. lia.
Qed.
Section WalkSeq.
Variable Q : nat.
Hypothesis HQ : 1 <= Q.
Variables (e : nat -> Z) (H : nat -> nat).
Hypothesis He : forall i, e (S i) = stepm Q (e i) (H i).
Lemma walk_seq k h l0 r : (forall i, i < k -> mOK Q (e i) (H i)) -> mOK Q (e k) h ->
  cfgR l0 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + e 0)) *> trainR (map H (seq 0 k) ++ [h]) r) -[tm]->*
  cfgR (ls l0 (dstk (map (fun i => lin3s2_train.mmem Q (e i)) (seq 0 (S k))))) 2 (enc (phiO Q (2 * Lp Q - 2)))
       (tc t1 *> [S0]^^(Z.to_nat (Uout Q + stepm Q (e k) h)) *> r).
Proof.
  intros HA Hh.
  pose proof (walk_run Q HQ (map H (seq 0 k) ++ [h]) (e 0) l0 r) as W.
  rewrite (wEnd_seq Q HQ e H He k 0 [h]), (wMs_seq Q HQ e H He k 0 [h]) in W. cbn [Nat.add wEnd wMs] in W.
  rewrite seq_S, map_app. cbn [Nat.add map]. apply W.
  apply (wOK_seq Q HQ e H He k 0 [h]).
  - intros i Hi. apply HA. lia.
  - cbn [Nat.add wOK]. split; [exact Hh | exact I].
Qed.
End WalkSeq.
Lemma ret_debris Kc m0 Ms n X : Forall (le 2) Kc ->
  lin3w_wipe.CHr 0inf (dstk (m0 :: Ms) ++ Kc ++ KA) (repeat Tp (S n)) X -[tm]->+
  Barr0 (retS Kc ([S0]^^(S m0) *> trainR (map S Ms ++ [n]) X)).
Proof.
  intro HK. rewrite app_assoc.
  pose proof (ret_run (dstk (m0 :: Ms) ++ Kc) (repeat Tp (S n)) X) as R.
  rewrite retS_app, retS_dstk, rs_tl0_rep in R. cbn [gtr] in R. rewrite gtr_train in R.
  apply R; [apply Forall_app; split; [apply dstk_ge2 | exact HK] | reflexivity].
Qed.
Lemma Mdeath_p p : 1 <= p -> Mdeath p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2.
Proof.
  destruct p as [|q]; [lia|]. intros _. rewrite lin3d31_child.Mdeath_cons. replace (S q - 1) with q by lia.
  f_equal. cbn [Lp]. lia.
Qed.
Lemma Lp_pos1 p : 1 <= Lp p.
Proof. destruct p; cbn [Lp]; lia. Qed.
Lemma trainR_snoc0 T : forall g Z0, 1 <= g -> trainR (T ++ [g - 1]) ([S0] *> Z0) = trainR (T ++ [g]) Z0.
Proof.
  induction T as [|h T IH]; intros g Z0 Hg; cbn [app trainR].
  - destruct g as [|g]; [lia|]. replace (S g - 1) with g by lia.
    change ([S0] *> Z0) with (S0 >> Z0). rewrite lin3w_episodes.zeros_snoc'. reflexivity.
  - rewrite IH by exact Hg. reflexivity.
Qed.
Section Body.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Definition eA0 : Z := (Z.of_nat gA0 - Uout (S p))%Z.
Definition eB0 : Z := (Z.of_nat gB0 - Uout p)%Z.
Fixpoint eAB (i : nat) : Z * Z :=
  match i with
  | O => (eA0, eB0)
  | S i' => let a' := stepm (S p) (fst (eAB i')) (S (lin3s2_train.mmem p (snd (eAB i')))) in
            (a', stepm p (snd (eAB i')) (S (lin3s2_train.mmem (S p) a')))
  end.
Definition eA (i : nat) : Z := fst (eAB i).
Definition eB (i : nat) : Z := snd (eAB i).
Definition mA (i : nat) : nat := lin3s2_train.mmem (S p) (eA i).
Definition mB (i : nat) : nat := lin3s2_train.mmem p (eB i).
Definition HA (i : nat) : nat := S (mB i).
Definition HB (i : nat) : nat := S (mA (S i)).
Lemma eA_S i : eA (S i) = stepm (S p) (eA i) (HA i).
Proof. reflexivity. Qed.
Lemma eB_S i : eB (S i) = stepm p (eB i) (HB i).
Proof. reflexivity. Qed.
Definition gd : nat := 6 * Lp p.
Definition SA (k : nat) (Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^gA0 *> trainR (map HA (seq 0 k) ++ [gd])
       (trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(N.to_nat Fb) *> R))).
Definition eAend (k : nat) : Z := stepm (S p) (eA k) gd.
Definition GN (k : nat) : N := Z.to_N (Uout (S p) + eAend k).
Definition n3 (k : nat) (x : N) : nat := Z.to_nat (aOf p x (GN k) - 2).
Definition eBend (k : nat) (x : N) : Z := stepm p (eB k) (n3 k x).
Definition FbN (k : nat) (x : N) : N := Z.to_N (eBend k x - Kd p).
Record CycOK (k : nat) (x Fb : N) : Prop := {
  cA_aff : forall i, i < k -> mOK (S p) (eA i) (HA i);
  cA_sp : mOK (S p) (eA k) gd;
  cFresh : FreshRun p x (GN k) Fb;
  cB_aff : forall i, i < k -> mOK p (eB i) (HB i);
  cB_sp : mOK p (eB k) (n3 k x);
  cKd : (Kd p <= eBend k x)%Z;
  cNB : NB <= hd O (map HB (seq 0 k) ++ [n3 k x]);
  cNA : NA <= HA 0 }.
Lemma gA0_eq : gA0 = Z.to_nat (Uout (S p) + eA 0).
Proof. change (eA 0) with eA0. unfold eA0. lia. Qed.
Lemma gB0_eq : gB0 = Z.to_nat (Uout p + eB 0).
Proof. change (eB 0) with eB0. unfold eB0. lia. Qed.
Lemma seq_map_shift (f : nat -> nat) k : map f (seq 1 k) = map (fun i => f (S i)) (seq 0 k).
Proof. rewrite <- seq_shift, map_map. reflexivity. Qed.
Variable xq : nat -> N.
Definition FbS (k0 : nat) (Fb0 : N) (d : nat) : N :=
  match d with O => Fb0 | S d' => FbN (k0 + d') (xq (k0 + d')) end.
Fixpoint RS (k0 : nat) (Fb0 : N) (R0 : side) (d : nat) : side :=
  match d with
  | O => R0
  | S d' => WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p (xq (k0 + d')) (FbS k0 Fb0 d'))) *> RS k0 Fb0 R0 d'
  end.
End Body.
