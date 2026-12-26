From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3d23_casc lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3d31_death lin3d31_child.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition stepInc (st : step) : nat := let '(k1, gc, k2, P2, s2) := st in 3 * k2 + 3 * N.to_nat k1.
Definition chainInc (cs : list step) (fin : step) : nat := fold_right (fun st acc => stepInc st + acc) (stepInc fin) cs.
Lemma chainInc_cons st cs fin : chainInc (st :: cs) fin = stepInc st + chainInc cs fin.
Proof. reflexivity. Qed.
Lemma stepb_sound_u P s G H st G' l0 n rest : stepb P s G H st = Some G' ->
  let '(_, _, _, P2, s2) := st in
  cfgR l0 n (enc (phiON P s)) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> rest)
    -[tm]->* cfgR l0 (stepInc st + n) (enc (phiON P2 s2)) (tc tE *> [S0]^^(N.to_nat G') *> rest).
Proof.
  destruct st as [[[[k1 gc] k2] P2] s2]. unfold stepb, stepInc.
  destruct ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N eqn:Hc;
    [|discriminate].
  apply andb_prop in Hc as [Hc Hu]. apply andb_prop in Hc as [Hk Hs].
  apply N.leb_le in Hk. apply N.leb_le in Hs. apply N.eqb_eq in Hu.
  destruct (iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[Y [| | | |]] u]|] eqn:Hi;
    try discriminate.
  destruct (rts_eqb Y (enc (phiON P2 s2)) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N) eqn:Hb;
    [|discriminate].
  intro E. inversion E; subst G'. clear E.
  apply andb_prop in Hb as [Hb _]. apply andb_prop in Hb as [HY HuH].
  apply rts_eqb_eq in HY. subst Y. apply N.leb_le in HuH.
  destruct (phi_jump_N (FO P tE) s k1 G l0 n (mk6 *> [S0]^^(N.to_nat H) *> rest) (or_introl eq_refl)
              ltac:(cbn [maxSN]; lia) Hk ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (G - usedFN (FO P tE) s k1)%N with (N.of_nat gc) in Hj by lia. rewrite Nat2N.id in Hj.
  rewrite (mark_ident _ tE gc (dgt gc ++ [T0]) tE l0 _ _ eq_refl) in Hj.
  destruct (iterC_steps_b k2 _ tE _ tE u H l0 (3 * N.to_nat k1 + n) rest Hi HuH) as [t2 [_ Hi2]].
  replace (3 * k2 + 3 * N.to_nat k1 + n) with (3 * k2 + (3 * N.to_nat k1 + n)) by lia.
  eapply evstep_trans; [apply (without_counter _ _ _ _ Hj)|]. exact (without_counter _ _ _ _ Hi2).
Qed.
Lemma finalb_sound_u P s G st P' s' u l0 n g r : finalb P s G st = Some (P', s', u) ->
  cfgR l0 n (enc (phiON P s)) (tc tE *> [S0]^^(N.to_nat G) *> DdE *> [S0]^^(u + g) *> r)
    -[tm]->* cfgR l0 (stepInc st + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  destruct st as [[[[k1 gc] k2] P2] s2]. unfold finalb, stepInc.
  destruct ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N eqn:Hc;
    [|discriminate].
  apply andb_prop in Hc as [Hc Hu]. apply andb_prop in Hc as [Hk Hs].
  apply N.leb_le in Hk. apply N.leb_le in Hs. apply N.eqb_eq in Hu.
  destruct (iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[Y [| | | |]] u0]|] eqn:Hi;
    try discriminate.
  destruct (rts_eqb Y (enc (phiON P2 s2))) eqn:Hb; [|discriminate].
  intro E. inversion E; subst P' s' u. clear E. apply rts_eqb_eq in Hb. subst Y.
  destruct (phi_jump_N (FO P tE) s k1 G l0 n (DdE *> [S0]^^(u0 + g) *> r) (or_introl eq_refl)
              ltac:(cbn [maxSN]; lia) Hk ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (G - usedFN (FO P tE) s k1)%N with (N.of_nat gc) in Hj by lia. rewrite Nat2N.id in Hj.
  rewrite (DdE_ident (enc (phiON P (s - k1))) gc) in Hj.
  destruct (iterC_steps k2 _ t1 _ t1 u0 l0 (3 * N.to_nat k1 + n) g r Hi) as [t2 [_ Hi2]].
  replace (3 * k2 + 3 * N.to_nat k1 + n) with (3 * k2 + (3 * N.to_nat k1 + n)) by lia.
  eapply evstep_trans; [apply (without_counter _ _ _ _ Hj)|]. exact (without_counter _ _ _ _ Hi2).
Qed.
Theorem chainb_sound_u Hs : forall cs P s G fin P' s' u l0 n g r, chainb P s G Hs cs fin = Some (P', s', u) ->
  cfgR l0 n (enc (phiON P s))
       (tc tE *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat Hs) (DdE *> [S0]^^(u + g) *> r))
    -[tm]->* cfgR l0 (chainInc cs fin + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  induction Hs as [|H Hs IH]; intros cs P s G fin P' s' u l0 n g r Hc.
  - destruct cs; [|discriminate]. cbn [chainb] in Hc. cbn [map trainR chainInc fold_right].
    exact (finalb_sound_u P s G fin P' s' u l0 n g r Hc).
  - destruct cs as [|st cs]; [discriminate|]. cbn [chainb] in Hc.
    destruct (stepb P s G H st) as [G'|] eqn:Hst; [|discriminate].
    pose proof (stepb_sound_u P s G H st G' l0 n (trainR (map N.to_nat Hs) (DdE *> [S0]^^(u + g) *> r)) Hst) as H1.
    destruct st as [[[[k1 gc] k2] P2] s2].
    pose proof (IH cs P2 s2 G' fin P' s' u l0 (stepInc (k1, gc, k2, P2, s2) + n) g r Hc) as H2.
    cbn [map trainR]. eapply evstep_trans; [exact H1|].
    rewrite chainInc_cons.
    match goal with |- _ -[tm]->* cfgR _ ?N _ _ => replace N with (chainInc cs fin + (stepInc (k1, gc, k2, P2, s2) + n)) by lia end.
    exact H2.
Qed.
Theorem child_entry_u P (rho k1 : N) gc W s K c Xr kr ur P0 s0 cs fin P' s' uf lb K0 n G2 g r :
  2 <= P -> (k1 <= rho)%N -> (rho <= LpN (S P) - 1)%N -> gc <= 3 ->
  enc (phiEN (S P) (rho - k1)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3] W = Some (2 :: s :: K) -> forallb (Nat.leb 2) (s :: K) = true ->
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp] = Xr ->
  iterC kr Xr tE = Some (enc (phiON P0 s0), tE, ur) -> (N.of_nat ur <= 6 * LpN P)%N ->
  chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin = Some (P', s', uf) ->
  (Kd P + Z.of_nat uf <= Z.of_nat G2 - Uout P)%Z ->
  Z.of_nat g = (Z.of_nat G2 - Uout P - Kd P - Z.of_nat uf)%Z ->
  cfgR (ls lb K0) n (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^(c + G2) *> r))
  -[tm]->+ cfgR (ls lb K0) (chainInc cs fin + 3 * kr + 3 + 3 * N.to_nat k1 + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  intros HP Hk Hr Hg HY HW HF Hd HX Hi Hu Hc HG Hgz.
  assert (HK : Forall (le 2) (lin3c9_glue.c7toks (keyE gc) s ++ K)).
  { apply lin3d23_casc.forallb_le2 in HF. inversion HF; subst.
    apply Forall_app. split; [|assumption].
    destruct gc as [|[|[|[|gc]]]]; cbn [keyE lin3c9_glue.c7toks]; repeat constructor; lia. }
  pose proof (bc_child P rho k1 gc W s K (ls lb K0) n c ([S0]^^G2 *> r) ltac:(lia) Hk Hr Hg HY HW Hd) as H1.
  rewrite <- zeros_add in H1.
  destruct (child_resume P (ls lb K0) (lin3c9_glue.c7toks (keyE gc) s ++ K) (3 + (3 * N.to_nat k1 + n)) G2 r
              HP HK ltac:(lia)) as (g' & Hg' & H2).
  rewrite <- app_assoc in H2.
  rewrite HX in H2.
  assert (Eg : g' = uf + g) by lia.
  assert (E6 : 6 * Lp P = ur + N.to_nat (6 * LpN P - N.of_nat ur)) by (rewrite LpN_eq in *; lia).
  destruct (iterC_steps kr Xr tE _ tE ur (ls lb K0) (3 + (3 * N.to_nat k1 + n)) (N.to_nat (6 * LpN P - N.of_nat ur))
              (trainR (dgaps (P - 1) ++ [6]) (DdE *> [S0]^^g' *> r)) Hi) as [t3 [_ H3]].
  pose proof (chainb_sound_u _ cs P0 s0 _ fin P' s' uf (ls lb K0) (3 * kr + (3 + (3 * N.to_nat k1 + n))) g r Hc) as H4.
  eapply progress_trans; [exact H1|]. eapply progress_evstep_trans; [exact H2|].
  rewrite E6.
  eapply evstep_trans; [exact (without_counter _ _ _ _ H3)|].
  rewrite dgaps_N, Eg.
  replace (chainInc cs fin + 3 * kr + 3 + 3 * N.to_nat k1 + n) with (chainInc cs fin + (3 * kr + (3 + (3 * N.to_nat k1 + n))))
    by lia.
  exact H4.
Qed.
Definition ChildCertU (Pb rho gbc P1 sf cE : nat) (U : Z) (inc : nat) : Prop :=
  forall lb K0 n G2 g r, (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
    cfgR (ls lb K0) n (enc (phiE Pb rho)) (tc tE *> [S0]^^gbc *> D7 (Vpl Pb) (tc tE *> [S0]^^(cE + G2) *> r))
    -[tm]->+ cfgR (ls lb K0) (inc + n) (enc (phiO P1 sf)) (tc t1 *> [S0]^^g *> r).
