From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d44_partial lin3s2_train lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend lin3d38_level0 lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3d42_bend lin3e23_body lin3e23_end lin3e25_body lin3e25_stop lin3e55_reent lin3e55_even.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Section PreE.
Variable p : nat.
Hypothesis Hp : 3 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eA := (eA p gA0 gB0).
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation gd := (gd p).
Local Notation fresh := lin3d44_partial.fresh.
Local Notation hc := lin3d32_climb.hc.
Variable k : nat.
Hypothesis Hk : 2 <= k.
Hypothesis MA : MemoAf p KAc KBc gA0 NA.
Hypothesis MB : MemoBf p KAc KBc gA0 gB0 NB.
Variables (Gs : N) (e : Z) (GB : N).
Let mR : nat := mRe (S p) e (6 * Lp p).
Local Notation LAk := (lin3e55_even.LA p KAc gA0 gB0 k).
Hypothesis HAff : forall i, i < k -> mOK (S p) (eA i) (HA i).
Hypothesis HGs : Z.of_N Gs = (Uout (S p) + eA k)%Z.
Hypothesis HNB : NB <= HB 0.
Hypothesis HBa : forall i, i < k - 1 -> mOK p (eB i) (HB i).
Hypothesis HBs : mOK p (eB (k - 1)) (S mR).
Hypothesis HGB : Z.of_N GB = (Uout p + stepm p (eB (k - 1)) (S mR))%Z.
Hypothesis HNA : NA <= HA 0.
Definition MidE (e2 st3 : Z) (X : side) : Q * tape :=
  lin3w_wipe.CHr 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA) (repeat Tp (S (lin3d42_bend.mshedB p 2)))
    ([S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (st3 - Kd (p - 1))) *> X))).
Definition ReCfg (st2 : Z) (Fb2 : nat) (X : side) : Q * tape :=
  cfgR (ls LAk [2; 3 + mR]) 2 (enc (phiO (S (S p)) (fresh (S (S p)))))
    (tc t1 *> [S0]^^(Z.to_nat (Uout (S (S p)) + st2)) *> trainR (hc (p - 1)) (Dd *> [S0]^^Fb2 *> X)).
Lemma seq_k : seq 0 k = O :: seq 1 (k - 1).
Proof. destruct k as [|k']; [lia|]. cbn [seq]. f_equal. f_equal. lia. Qed.
Lemma hd_k h : hd O (map HB (seq 0 (k - 1)) ++ [S mR; h]) = HB 0.
Proof. destruct k as [|[|k']]; try lia. reflexivity. Qed.
Lemma bhalfE (h : nat) (e2 st3 : Z) X : Fin X -> bevenChk p GB (N.of_nat h) = Some (e2, st3) ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->+ MidE e2 st3 X.
Proof.
  intros HX HBE.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)).
  { pose proof (hd_k h) as Eh.
    destruct (map HB (seq 0 (k - 1)) ++ [S mR; h]) as [|h0 T] eqn:EL.
    - destruct (map HB (seq 0 (k - 1))); discriminate.
    - cbn [hd] in Eh. subst h0. cbn [trainR]. exact (MB (HB 0) (trainR T X) (Fin_trainR T _ HX) HNB). }
  pose proof (walk_seq p ltac:(lia) eB HB (eB_S p gA0 gB0) (k - 1) (S mR) (ls 0inf (KBc ++ KA)) (trainR [h] X) HBa HBs) as W5.
  rewrite <- (gB0_eq p ltac:(lia) gA0 gB0) in W5.
  replace (S (k - 1)) with k in W5 by lia.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 k)) with (map mB (seq 0 k)) in W5.
  rewrite <- ls_app', <- trainR_app, <- app_assoc in W5. cbn [app] in W5.
  destruct (beven_run p GB (N.of_nat h) e2 st3 (ls 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA)) 2 X HBE)
    as (p' & EP & Hp' & Ee2 & Est3 & HKd & W6).
  assert (EP1 : S p' = p - 1) by lia. rewrite EP1 in W6.
  rewrite Nat2N.id in W6.
  replace (N.to_nat GB) with (Z.to_nat (Uout p + stepm p (eB (k - 1)) (S mR))) in W6 by lia.
  cbn [trainR] in W5.
  eapply evstep_progress_trans; [exact W4|].
  eapply evstep_progress_trans; [exact W5|].
  exact W6.
Qed.
Lemma ahalfE (e2 st3 st2 : Z) X : Fin X ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  MidE e2 st3 X -[tm]->+ ReCfg st2 (Z.to_nat (st3 - Kd (p - 1))) X.
Proof.
  intros HX HR2.
  pose proof seq_k as Eseq.
  unfold MidE. set (Fb2 := Z.to_nat (st3 - Kd (p - 1))). set (hM := S (lin3s2_train.mmem (p - 1) e2)) in *.
  set (Y := trainR (hc (p - 1)) (Dd *> [S0]^^Fb2 *> X)).
  assert (EY : [S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
                 (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^Fb2 *> X)) = [S0] *> trainR [hM] Y).
  { cbn [map trainR]. rewrite (rs_tl0_rep 6). change Ddeath with Dd. rewrite death_tail. reflexivity. }
  rewrite EY. rewrite Eseq. cbn [map].
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 (k - 1))) (lin3d42_bend.mshedB p 2) ([S0] *> trainR [hM] Y) HKB) as W7.
  rewrite mshedB_2 in W7 |- *.
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  change (6 * Lp p) with gd in W7 |- *.
  rewrite trainR_snoc0 in W7 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 (k - 1))) ++ [gd]) (trainR [hM] Y))).
  { apply Fin_trainR, Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  pose proof (walkA p Hp KAc gA0 gB0 k ltac:(lia) (trainR [gd; hM] Y) HAff) as W9.
  rewrite Eseq in W9. cbn [map trainR] in W9.
  rewrite (map_map mB S) in W7, W8.
  change (fun i => S (mB i)) with HA in W7, W8.
  change (S (mB 0)) with (HA 0) in W7.
  rewrite trainR_app in W7, W8. cbn [trainR] in W7, W8.
  destruct (reent_run (S p) Gs (6 * LpN p) (N.of_nat hM) e st2 LAk Y ltac:(lia) HR2) as (Ee & Est & Hst & W10).
  rewrite LpN_nat6, Nat2N.id in W10. fold mR in W10.
  replace (N.to_nat Gs) with (Z.to_nat (Uout (S p) + eA k)) in W10 by lia.
  change (6 * Lp p) with gd in W10. cbn [trainR] in W10.
  unfold ReCfg. fold Y.
  eapply progress_evstep_trans; [exact W7|].
  eapply evstep_trans; [exact W8|].
  eapply evstep_trans; [exact W9|].
  apply progress_evstep. exact W10.
Qed.
Definition K1E : list nat := [2; 3 + mR] ++ dstk (map mA (seq 0 k)).
Lemma K1E_dstk : K1E = dstk (mA 0 :: (map mA (seq 1 (k - 1)) ++ [mR])).
Proof. unfold K1E. rewrite <- dstk_snoc', seq_k. reflexivity. Qed.
Lemma retS_K1E (h : nat) X :
  retS (K1E ++ KAc) ([S0]^^h *> X) = retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X).
Proof.
  rewrite K1E_dstk, retS_app, retS_dstk. cbn [gtr]. rewrite gtr_train.
  rewrite map_app, (seq_map_shift mA (k - 1)), map_map. cbn [map]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma ret_K1E (n : nat) X :
  lin3w_wipe.CHr 0inf (K1E ++ KAc ++ KA) (repeat Tp (S n)) X -[tm]->+
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; n]) X)).
Proof.
  rewrite K1E_dstk.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 (k - 1)) ++ [mR]) n X HKA) as W3.
  assert (ET : map S (map mA (seq 1 (k - 1)) ++ [mR]) ++ [n] = map HB (seq 0 (k - 1)) ++ [S mR; n]).
  { rewrite map_app, (seq_map_shift mA (k - 1)), map_map. cbn [map]. rewrite <- app_assoc. reflexivity. }
  rewrite ET in W3. exact W3.
Qed.
Lemma halfE (h : nat) (e2 st3 st2 : Z) X : Fin X -> bevenChk p GB (N.of_nat h) = Some (e2, st3) ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->+
  ReCfg st2 (Z.to_nat (st3 - Kd (p - 1))) X.
Proof.
  intros HX HBE HR2.
  eapply progress_trans; [exact (bhalfE h e2 st3 X HX HBE) | exact (ahalfE e2 st3 st2 X HX HR2)].
Qed.
Theorem memo_prefixE (t : nat) (e2 st3a st3b st2 : Z) (a : Z) (g' : nat) (G : nat) X : Fin X -> 3 <= t ->
  bevenChk p GB (N.of_nat (t - 2)) = Some (e2, st3a) ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  OffOvf (S (S p)) (hc (p - 1)) (2 * p + 5) (Z.to_N (Uout (S (S p)) + st2)) (Z.to_N (st3a - Kd (p - 1))) a g' ->
  (5 <= a)%Z ->
  bevenChk p GB (Z.to_N (a - 2)) = Some (e2, st3b) ->
  Barr0 (retS ([2; t] ++ K1E ++ KAc) ([S0]^^G *> X)) -[tm]->+
  ReCfg st2 (Z.to_nat (st3b - Kd (p - 1))) (WOv (2 * p + 5) *> [S0]^^g' *> mk6 *> [S0]^^G *> X).
Proof.
  intros HX Ht HBE1 HR2 HO Ha HBE2.
  set (X1 := mk6 *> [S0]^^G *> X).
  assert (HX1 : Fin X1) by (apply (Fin_app mk6), Fin_pow, HX).
  set (X2 := WOv (2 * p + 5) *> [S0]^^g' *> X1).
  assert (HX2 : Fin X2) by (apply Fin_app, Fin_pow, HX1).
  assert (E0 : retS ([2; t] ++ K1E ++ KAc) ([S0]^^G *> X) = retS (K1E ++ KAc) ([S0]^^(t - 2) *> X1)).
  { reflexivity. }
  rewrite E0, retS_K1E.
  eapply progress_trans; [exact (halfE (t - 2) e2 st3a st2 X1 HX1 HBE1 HR2)|].
  unfold ReCfg at 1.
  destruct (HO 0inf (K1E ++ KAc ++ KA) X1) as (rho & nE & Ea & W2).
  rewrite !Z_N_nat in W2. fold X2 in W2.
  assert (EL : ls LAk [2; 3 + mR] = ls 0inf (K1E ++ KAc ++ KA)).
  { unfold lin3e55_even.LA, K1E. rewrite <- ls_app', <- app_assoc. reflexivity. }
  rewrite EL.
  eapply progress_trans; [exact W2|].
  set (n3 := Z.to_nat (a - 2)).
  assert (En : 3 + (3 * rho + nE) = n3) by (unfold n3; lia).
  rewrite En.
  eapply progress_trans; [exact (ret_K1E n3 X2)|].
  replace (Z.to_N (a - 2)) with (N.of_nat n3) in HBE2 by (unfold n3; lia).
  exact (halfE n3 e2 st3b st2 X2 HX2 HBE2 HR2).
Qed.
End PreE.
