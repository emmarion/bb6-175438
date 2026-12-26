From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d44_partial lin3m1_shed lin3s2_train lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend lin3d38_level0 lin3m2_ahalf lin3e23_body lin3e23_end lin3e25_body.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Section Memo.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation SA := (SA p KAc gA0 gB0).
Local Notation gd := (gd p).
Hypothesis MA : MemoAf p KAc KBc gA0 NA.
Hypothesis MB : MemoBf p KAc KBc gA0 gB0 NB.
Lemma bhalfF k h X : Fin X ->
  (forall i, i < k -> mOK p (eB i) (HB i)) -> mOK p (eB k) h -> (Kd p <= stepm p (eB k) h)%Z ->
  NB <= hd O (map HB (seq 0 k) ++ [h]) -> NA <= HA 0 ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h]) X)) -[tm]->*
  SA (S k) (Z.to_N (stepm p (eB k) h - Kd p)) X.
Proof using Hp HKB MA MB.
  intros HX HBa HBs HKd HNB HNA.
  pose proof (walk_seq p Hp eB HB (eB_S p gA0 gB0) k h (ls 0inf (KBc ++ KA)) X HBa HBs) as W5.
  rewrite <- (gB0_eq p Hp gA0 gB0) in W5.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 (S k))) with (map mB (seq 0 (S k))) in W5.
  rewrite <- ls_app' in W5.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h]) X)) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 k) ++ [h]) X)).
  { destruct (map HB (seq 0 k) ++ [h]) as [|h0 T] eqn:EL.
    - destruct (map HB (seq 0 k)); discriminate.
    - cbn [hd] in HNB. cbn [trainR]. exact (MB h0 (trainR T X) (Fin_trainR T X HX) HNB). }
  destruct HBs as (_ & _ & _ & HBpos).
  set (eE := stepm p (eB k) h) in *.
  pose proof (lin3m1_shed.train_free_x p eE (Z.to_nat (Uout p + eE)) 0inf []
                (dstk (map mB (seq 0 (S k))) ++ KBc ++ KA) 2 X Hp (Forall_nil _) ltac:(lia) HKd) as W6.
  cbn [app] in W6.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W6. cbn [hd tl lin3w_episodes.fw fold_left] in W6.
  rewrite (rs_tl0_rep 6) in W6.
  change lin3d27_death.Ddeath with Dd in W6.
  rewrite death_tail in W6.
  change (6 * Lp p) with gd in W6.
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 k)) (gd - 1)
                ([S0] *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eE - Kd p)) *> X)) HKB) as W7.
  change (mB 0 :: map mB (seq 1 k)) with (map mB (seq 0 (S k))) in W7.
  eapply evstep_trans; [exact W4|].
  eapply evstep_trans; [exact W5|].
  apply progress_evstep.
  eapply progress_trans; [exact W6|].
  eapply progress_evstep_trans; [exact W7|].
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  rewrite trainR_snoc0 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 k)) ++ [gd])
                 (trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eE - Kd p)) *> X)))).
  { apply Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  unfold lin3e23_body.SA.
  replace (N.to_nat (Z.to_N (eE - Kd p))) with (Z.to_nat (eE - Kd p)) by lia.
  change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app trainR].
  rewrite (map_map mB S) in W8 |- *. change (fun i => S (mB i)) with HA in W8 |- *.
  exact W8.
Qed.
Definition StopCfg (k : nat) (Gs Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (dstk (map mA (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat Gs) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Definition StopOvf (Gs g : N) (a : Z) (g' : nat) : Prop := forall l K rr, exists rho nE,
  (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
  cfgR (ls l K) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat Gs) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE)))) (WOv (2 * p + 5) *> [S0]^^g' *> rr).
Section Static.
Variables (k : nat) (Gs : N).
Hypothesis HSt : forall Fb R, SA (S k) Fb R -[tm]->* StopCfg (S k) Gs Fb R.
Hypothesis HBa : forall i, i < k -> mOK p (eB i) (HB i).
Hypothesis HNA : NA <= HA 0.
Theorem static_half Fb R (a : Z) g' : Fin R -> StopOvf Gs Fb a g' ->
  let h := Z.to_nat (a - 2) in
  mOK p (eB k) h -> (Kd p <= stepm p (eB k) h)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h]) ->
  SA (S k) Fb R -[tm]->* SA (S k) (Z.to_N (stepm p (eB k) h - Kd p)) (WOv (2 * p + 5) *> [S0]^^g' *> R).
Proof using Hp HKA HKB MA MB HSt HBa HNA.
  intros HR HO h HBs HKd HNB.
  set (X := WOv (2 * p + 5) *> [S0]^^g' *> R).
  assert (HX : Fin X) by (apply Fin_app, Fin_pow, HR).
  eapply evstep_trans; [exact (HSt Fb R)|]. unfold StopCfg.
  destruct (HO 0inf (dstk (map mA (seq 0 (S k))) ++ KAc ++ KA) R) as (rho & nE & Ea & W2).
  assert (En : 3 + (3 * rho + nE) = h) by (unfold h; lia).
  rewrite En in W2. fold X in W2.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 k)) h X HKA) as W3.
  change (mA 0 :: map mA (seq 1 k)) with (map mA (seq 0 (S k))) in W3.
  rewrite (seq_map_shift mA k), map_map in W3. change (fun i => S (mA (S i))) with HB in W3.
  eapply evstep_trans; [apply progress_evstep; exact W2|].
  eapply evstep_trans; [apply progress_evstep; exact W3|].
  exact (bhalfF k h X HX HBa HBs HKd HNB HNA).
Qed.
Theorem memo_prefix (m' G : nat) X (a : Z) g' : Fin X ->
  let h1 := S m' in
  let X1 := mk6 *> [S0]^^G *> X in
  let Fb1 := Z.to_N (stepm p (eB k) h1 - Kd p) in
  let h2 := Z.to_nat (a - 2) in
  let Fb2 := Z.to_N (stepm p (eB k) h2 - Kd p) in
  mOK p (eB k) h1 -> (Kd p <= stepm p (eB k) h1)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h1]) ->
  StopOvf Gs Fb1 a g' ->
  mOK p (eB k) h2 -> (Kd p <= stepm p (eB k) h2)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h2]) ->
  Barr0 (retS (dstk (map mA (seq 0 (S k)) ++ [m']) ++ KAc) ([S0]^^G *> X)) -[tm]->*
  StopCfg (S k) Gs Fb2 (WOv (2 * p + 5) *> [S0]^^g' *> X1).
Proof using Hp HKA HKB MA MB HSt HBa HNA.
  intros HX h1 X1 Fb1 h2 Fb2 HB1 HK1 HN1 HO HB2 HK2 HN2.
  assert (HX1 : Fin X1) by (apply (Fin_app mk6), Fin_pow, HX).
  assert (E0 : retS (dstk (map mA (seq 0 (S k)) ++ [m']) ++ KAc) ([S0]^^G *> X) =
               retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h1]) X1)).
  { rewrite retS_app, retS_dstk. change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app gtr].
    rewrite gtr_train, map_app, (seq_map_shift mA k), !map_map. change (fun i => S (mA (S i))) with HB.
    cbn [map]. rewrite <- app_assoc. cbn [app]. rewrite (trainR_app (map HB (seq 0 k)) [h1; G]).
    rewrite (trainR_app (map HB (seq 0 k)) [h1]). reflexivity. }
  rewrite E0.
  eapply evstep_trans; [exact (bhalfF k h1 X1 HX1 HBa HB1 HK1 HN1 HNA)|].
  eapply evstep_trans; [exact (static_half Fb1 X1 a g' HX1 HO HB2 HK2 HN2)|].
  apply HSt.
Qed.
End Static.
End Memo.
