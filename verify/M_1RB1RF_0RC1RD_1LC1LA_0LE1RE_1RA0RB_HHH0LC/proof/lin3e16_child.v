From L3 Require Import b2_to_s3_walk c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e9_to_e16_pi r_to_t_count s_frame_to_shed.
From L3 Require lin3r13_tlaw lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump.
Import lin3r_round lin3r_count lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3m1_ucert lin3m3_child lin3r13_psi lin3e16_pi.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
(* qf at slope zero reads the offset. Slope one adds the position,
   and its output slope uniquely determines the number of digits. *)
Lemma qf_observations A B : (forall e, qf A (0,e)%Z = qf B (0,e)%Z) ->
  pos A = pos B /\ rl A = rl B /\ dig A = dig B.
Proof.
  intro H. pose proof (f_equal fst (H 0%Z)) as C. rewrite !qf_pw in C. cbn [fst] in C.
  specialize (H 1%Z). change (q3 A = q3 B) in H.
  pose proof (f_equal snd H) as D. rewrite !q3_snd in D. apply pow_m2_inj in D.
  apply (f_equal fst) in H. rewrite !q3_pos in H. unfold cntZ in *. lia.
Qed.
Lemma Dt_3k k : Dt (3 + k) = repeat Tp k ++ [T1].
Proof. unfold Dt. cbn [Nat.add Nat.eqb]. replace (S (S (S k)) - 3)%nat with k by lia. reflexivity. Qed.
Lemma Dt_4k k : Dt (S (3 + k)) = repeat Tp (S k) ++ [T1].
Proof. change (S (3 + k)) with (3 + S k)%nat. apply Dt_3k. Qed.
Lemma head_tok gc s C : (gc <= 3)%nat -> (2 <= s)%nat ->
  (pos (C ++ dec (lin3c9_glue.c7toks (keyE gc) s)) = -2 * pos (C ++ Dt s ++ [T0]) + 2 * Z.of_nat gc)%Z /\
  rl (C ++ dec (lin3c9_glue.c7toks (keyE gc) s)) = (rl (C ++ Dt s ++ [T0]) + 3 + gc)%nat /\
  dig (C ++ dec (lin3c9_glue.c7toks (keyE gc) s)) = S (dig (C ++ Dt s ++ [T0])).
Proof.
  intros Hg Hs. unfold pos. rewrite !pw_app, !rl_app, !dig_app.
  destruct (pw C) as [a w].
  destruct gc as [|[|[|[|gc]]]]; [| | | |lia]; cbn [keyE lin3c9_glue.c7toks dec app];
    change (Dt 2) with [T0]; change (Dt 3) with [T1];
    (destruct (scases s Hs) as [-> | [k ->]];
     [ change (Dt 2) with [T0]; change (Dt 3) with [T1]; cbn [app pw fst snd rl rtl dig]; repeat split; lia
     | rewrite ?Dt_4k, ?Dt_3k, <- ?app_assoc, ?pw_repTp, ?rl_app, ?rl_rep, ?dig_app, ?dig_repTp;
       cbn [app pw fst snd rl rtl dig]; rewrite ?Nat2Z.inj_succ; repeat split; lia ]).
Qed.
Lemma psweep_stack W s K gc : lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  Forall (le 2) (lin3c9_glue.c7toks (keyE gc) s ++ K).
Proof.
  intro H. pose proof (end_stack _ _ (lin3s_frame.psweep_end W _ _ H)) as T.
  apply Forall_cons_iff in T as [_ T]. apply Forall_cons_iff in T as [Hs HK].
  destruct gc as [|[|[|gc]]]; cbn [keyE lin3c9_glue.c7toks]; repeat (apply Forall_cons; [lia|]); assumption.
Qed.
Lemma psweep_head W s K gc : lin3s_frame.psweep [3] W = Some (2 :: s :: K) -> gc <= 3 ->
  let X := Tp :: dec (lin3c9_glue.c7toks (keyE gc) s ++ K) in
  pos X = (-2 * pos (Tp :: T1 :: W) + 2 * Z.of_nat gc)%Z /\
  rl X = rl (Tp :: T1 :: W) + 3 + gc /\
  dig X = S (dig (Tp :: T1 :: W)).
Proof.
  intros H Hg. apply lin3s_frame.psweep_end in H.
  pose proof (end_stack _ _ H) as T.
  apply Forall_cons_iff in T as [_ T]. apply Forall_cons_iff in T as [Hs _].
  assert (E : forall e, qf (Tp :: dec K ++ Dt s ++ [T0]) (0,e)%Z = qf (Tp :: T1 :: W) (0,e)%Z).
  { intro e. pose proof (proj1 (lin3t_count.sweepE_q_end (0,e)%Z W [3] _ ltac:(repeat constructor) H)) as V.
    unfold lin3t_count.VBp in V. rewrite app_nil_r in V. cbn [dec app] in V.
    rewrite <- app_assoc in V. exact V. }
  destruct (qf_observations _ _ E) as (P & R & D).
  cbn zeta. rewrite dec_app, <- P, <- R, <- D. exact (head_tok gc s (Tp :: dec K) Hg Hs).
Qed.
Lemma wfold_observations K : Forall (le 2) K ->
  let Y := lin3d23_casc.wfold K [Tp] in
  pos Y = pos (Tp :: dec K) /\ rl Y = rl (Tp :: dec K) /\ dig Y = dig (Tp :: dec K).
Proof.
  intros HK Y. apply qf_observations. intro e.
  pose proof (lin3t_count.walk_qp (0,e)%Z K [Tp] _ (lin3w_wipe.walk_fold K [Tp] HK eq_refl)
    (ex_intro _ [] (or_intror eq_refl))) as Q.
  unfold lin3t_count.VHp in Q. cbn [tl0] in Q. rewrite app_nil_r in Q. exact Q.
Qed.
Local Open Scope Z_scope.
Definition gfold (v : Z) (Hs : list N) : Z := fold_left (fun v H => 4 * v - Z.of_N H) Hs v.
Definition csum (Hs : list N) : Z := fold_right (fun H a => Z.of_N H + 6 + a) 0 Hs.
Definition cO (P : nat) (s : N) : Z := Z.of_nat (rl (enc (phiON P s))).
Definition cE (P : nat) (rho : N) : Z := Z.of_nat (rl (enc (phiEN P rho))).
Lemma cellsFN_O P s : Z.of_nat (cellsFN (FO P tE) s) = cO P s.
Proof. unfold cellsFN, cO. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma cellsFN_E P s : Z.of_nat (cellsFN (FE P tE) s) = cE P s.
Proof. unfold cellsFN, cE. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r. reflexivity. Qed.
(* The same certificate moves the tape and accounts for the cells it
   consumes. The two conclusions use the very same intermediate run. *)
Import lin3r_rules lin3c2_coll lin3c2_phi lin3d25_comp lin3d25_train lin3d27_death lin3d31_death.
Theorem stepb_law P s G H st G' : stepb P s G H st = Some G' ->
  let '(_, _, _, P2, s2) := st in
  (forall l0 n rest,
    cfgR l0 n (enc (phiON P s)) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> rest)
      -[tm]->* cfgR l0 (stepInc st + n) (enc (phiON P2 s2)) (tc tE *> [S0]^^(N.to_nat G') *> rest)) /\
  P2 = S P /\
  pos (enc (phiON P2 s2)) - Z.of_N G' = 4 * (pos (enc (phiON P s)) - Z.of_N G) - Z.of_N H /\
  Z.of_nat (stepInc st) + cO P2 s2 + Z.of_N G' = cO P s + Z.of_N G + 6 + Z.of_N H.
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
  split.
  { intros l0 n rest.
    destruct (phi_jump_N (FO P tE) s k1 G l0 n (mk6 *> [S0]^^(N.to_nat H) *> rest) (or_introl eq_refl)
                ltac:(cbn [maxSN]; lia) Hk ltac:(lia)) as [t [_ Hj]].
    cbn [phiFN fst snd] in Hj.
    replace (G - usedFN (FO P tE) s k1)%N with (N.of_nat gc) in Hj by lia. rewrite Nat2N.id in Hj.
    rewrite (mark_ident _ tE gc (dgt gc ++ [T0]) tE l0 _ _ eq_refl) in Hj.
    destruct (iterC_steps_b k2 _ tE _ tE u H l0 (3 * N.to_nat k1 + n) rest Hi HuH) as [t2 [_ Hi2]].
    rewrite <- Nat.add_assoc.
    eapply evstep_trans; [apply (without_counter _ _ _ _ Hj)|]. exact (without_counter _ _ _ _ Hi2). }
  destruct (iterC_pos _ _ _ _ _ (or_introl eq_refl) Hi) as [Hp Hd].
  pose proof (iterC_cells _ _ _ _ _ _ Hi) as HC. cbn [tlen tc length] in HC.
  destruct (pos_mark (enc (phiON P (s - k1))) gc) as (M1 & M2 & M3).
  rewrite M1 in Hp. rewrite M2, !digO in Hd. rewrite M3 in HC.
  pose proof (jumpO_pos P s k1 Hs Hk) as HJ.
  pose proof (jump_cells (FO P tE) s k1 (or_introl eq_refl) Hs Hk) as HJC. rewrite !cellsFN_O in HJC.
  unfold cO in *. repeat split; lia.
Qed.
Theorem finalb_law P s G st P' s' u : finalb P s G st = Some (P', s', u) ->
  (forall l0 n g r,
    cfgR l0 n (enc (phiON P s)) (tc tE *> [S0]^^(N.to_nat G) *> DdE *> [S0]^^((u + g)%nat) *> r)
      -[tm]->* cfgR l0 (stepInc st + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r)) /\
  P' = S (S P) /\
  pos (enc (phiON P' s')) = 16 * (pos (enc (phiON P s)) - Z.of_N G) - 4 - Z.of_nat u /\
  Z.of_nat (stepInc st) + cO P' s' = cO P s + Z.of_N G + 13 + Z.of_nat u.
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
  split.
  { intros l0 n g r.
    destruct (phi_jump_N (FO P tE) s k1 G l0 n (DdE *> [S0]^^((u0 + g)%nat) *> r) (or_introl eq_refl)
                ltac:(cbn [maxSN]; lia) Hk ltac:(lia)) as [t [_ Hj]].
    cbn [phiFN fst snd] in Hj.
    replace (G - usedFN (FO P tE) s k1)%N with (N.of_nat gc) in Hj by lia. rewrite Nat2N.id in Hj.
    rewrite (DdE_ident (enc (phiON P (s - k1))) gc) in Hj.
    destruct (iterC_steps k2 _ t1 _ t1 u0 l0 (3 * N.to_nat k1 + n) g r Hi) as [t2 [_ Hi2]].
    rewrite <- Nat.add_assoc.
    eapply evstep_trans; [apply (without_counter _ _ _ _ Hj)|]. exact (without_counter _ _ _ _ Hi2). }
  destruct (iterC_pos _ _ _ _ _ (or_intror eq_refl) Hi) as [Hp Hd].
  pose proof (iterC_cells _ _ _ _ _ _ Hi) as HC. cbn [tlen tc length] in HC.
  destruct (pos_markD (enc (phiON P (s - k1))) gc) as (M1 & M2 & M3).
  rewrite M1 in Hp. rewrite M2, !digO in Hd. rewrite M3 in HC.
  pose proof (jumpO_pos P s k1 Hs Hk) as HJ.
  pose proof (jump_cells (FO P tE) s k1 (or_introl eq_refl) Hs Hk) as HJC. rewrite !cellsFN_O in HJC.
  unfold cO in *. repeat split; lia.
Qed.
Theorem chainb_law Hs : forall cs P s G fin P' s' u, chainb P s G Hs cs fin = Some (P', s', u) ->
  (forall l0 n g r,
    cfgR l0 n (enc (phiON P s))
         (tc tE *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat Hs) (DdE *> [S0]^^((u + g)%nat) *> r))
      -[tm]->* cfgR l0 (chainInc cs fin + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r)) /\
  P' = (P + length Hs + 2)%nat /\
  pos (enc (phiON P' s')) = 16 * gfold (pos (enc (phiON P s)) - Z.of_N G) Hs - 4 - Z.of_nat u /\
  Z.of_nat (chainInc cs fin) + cO P' s' = cO P s + Z.of_N G + csum Hs + 13 + Z.of_nat u.
Proof.
  induction Hs as [|H Hs IH]; intros cs P s G fin P' s' u Hc.
  - destruct cs; [|discriminate]. cbn [chainb] in Hc. cbn [length gfold fold_left csum fold_right chainInc].
    destruct (finalb_law P s G fin P' s' u Hc) as (Run & E1 & E2 & E3).
    split; [exact Run|repeat split; lia].
  - destruct cs as [|st cs]; [discriminate|]. cbn [chainb] in Hc.
    destruct (stepb P s G H st) as [G'|] eqn:Hst; [|discriminate].
    pose proof (stepb_law P s G H st G' Hst) as L1.
    destruct st as [[[[k1 gc] k2] P2] s2]. destruct L1 as (Step & E1 & E2 & E3).
    destruct (IH cs P2 s2 G' fin P' s' u Hc) as (Rest & F1 & F2 & F3).
    rewrite chainInc_cons. split.
    { intros l n g r. cbn [map trainR].
      rewrite (Nat.add_comm (stepInc _) (chainInc cs fin)), <- Nat.add_assoc.
      eapply evstep_trans; [apply Step|apply Rest]. }
    cbn [length gfold fold_left csum fold_right].
    change (fold_left (fun v H0 => 4 * v - Z.of_N H0) Hs ?v) with (gfold v Hs).
    change (fold_right (fun H0 a => Z.of_N H0 + 6 + a) 0 Hs) with (csum Hs).
    replace (4 * (pos (enc (phiON P s)) - Z.of_N G) - Z.of_N H) with (pos (enc (phiON P2 s2)) - Z.of_N G') by lia.
    repeat split; lia.
Qed.
Lemma gapsN_len q : length (gapsN q) = q.
Proof. unfold gapsN. rewrite length_map, length_rev, length_seq. reflexivity. Qed.
Theorem childChk_law P rho gbc ct P' s' uf inc c : childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  ChildCertU (S P) (N.to_nat rho) (N.to_nat gbc) P' (N.to_nat s') c
    (Uout P + Kd P + Z.of_nat uf) (N.to_nat inc) /\
  (2 <= P)%nat /\ (rho < LpN (S P))%N /\
  P' = (2 * P + 3)%nat /\
  pos (enc (phiON P' s')) =
    16 * gfold (-2 * (pos (enc (phiEN (S P) rho)) - Z.of_N gbc) - 6 * Z.of_N (LpN P)) (gapsN (P - 1) ++ [6%N])
    - 4 - Z.of_nat uf /\
  Z.of_N inc + cO P' s' =
    cE (S P) rho + Z.of_N gbc + 6 * Z.of_N (LpN P) + csum (gapsN (P - 1) ++ [6%N]) + 19 + Z.of_nat uf.
Proof.
  destruct ct as [[[[[[k1 gc] kr] P0] s0] cs] fin]. unfold childChk, childChkHead.
  rewrite lin3s4_traing.usedW_eq, entryWord_eq, lin3s5_child.evenHead, (lin3s5_child.phiONW2_eq P0 s0).
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool eqn:Eb; [|discriminate].
  rewrite <-!Bool.andb_assoc,!Bool.andb_true_iff in Eb.
  destruct Eb as (HP & Hk & Hr & Hg & Hgbc).
  apply Nat.leb_le in HP. apply N.leb_le in Hk. apply N.leb_le in Hr.
  apply Nat.leb_le in Hg. apply N.eqb_eq in Hgbc.
  destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c0]|] eqn:Ed; try discriminate.
  destruct (rts_eqb Yd _) eqn:EY; [|discriminate]. apply rts_eqb_eq in EY.
  destruct (enc (phiEN (S P) (rho - k1))) as [|[] [|[] W]] eqn:EW; try discriminate.
  destruct (lin3s_frame.psweep [3%nat] W) as [[|[|[|[|]]] [|s K]]|] eqn:Ep; try discriminate.
  destruct (iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE)
    as [[[Y [| | | |]] ur]|] eqn:Ei; try discriminate.
  destruct (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool eqn:Eb2; [|discriminate].
  apply andb_prop in Eb2 as [EY2 Hu]. apply rts_eqb_eq in EY2. subst Y. apply N.leb_le in Hu.
  destruct (chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin) as [[[P1 s1] u1]|] eqn:Ec;
    [|discriminate].
  intro H. injection H as <- <- <- <- <-.
  assert (Hr' : (rho < LpN (S P))%N) by (pose proof (lin3s7_blk.LpN_pos (S P)); lia).
  pose proof (psweep_stack W s K gc Ep) as HKp.
  destruct (psweep_head W s K gc Ep Hg) as (T1' & T2' & T3').
  destruct (chainb_law _ _ _ _ _ _ _ _ _ Ec) as (Chain & C1 & C2 & C3).
  split.
  { intros lb K0 n G2 g r Room Gap.
    rewrite lin3d31_orbit.phiE_N, lin3d31_orbit.phiO_N, incOf_eq.
    rewrite VplN_eq, EY, lin3m3_reent.phiONW2_fresh in Ed by lia.
    replace (N.to_nat gbc) with (N.to_nat (usedFN (FE (S P) tE) rho k1) + gc)%nat by lia.
    pose proof (bc_child P rho k1 gc W s K (ls lb K0) n c0 ([S0]^^G2 *> r)
      ltac:(lia) Hk Hr Hg EW Ep Ed) as Enter. rewrite <- zeros_add in Enter.
    destruct (child_resume P (ls lb K0) _ (3 + (3 * N.to_nat k1 + n)) G2 r
      HP HKp ltac:(lia)) as (g' & Left & Resume). rewrite <- app_assoc in Resume.
    assert (E6 : (6 * Lp P = ur + N.to_nat (6 * LpN P - N.of_nat ur))%nat) by
      (rewrite LpN_eq in *; lia).
    replace g' with (u1 + g)%nat in Resume by lia.
    eapply progress_trans; [exact Enter|]. eapply progress_evstep_trans; [exact Resume|].
    rewrite E6, dgaps_N.
    destruct (iterC_steps kr _ tE _ tE ur (ls lb K0) (3 + (3 * N.to_nat k1 + n))
      (N.to_nat (6 * LpN P - N.of_nat ur))
      (trainR (map N.to_nat (gapsN (P - 1) ++ [6%N])) (DdE *> [S0]^^((u1 + g)%nat) *> r))
      Ei) as [t [_ Across]].
    eapply evstep_trans; [exact (without_counter _ _ _ _ Across)|].
    rewrite <- !Nat.add_assoc. apply Chain. }
  split; [exact HP|]. split; [exact Hr'|].
  destruct (wfold_observations _ HKp) as (PR & B2 & B3).
  destruct (iterC_pos _ _ _ _ _ (or_introl eq_refl) Ei) as [Hp Hd].
  pose proof (iterC_cells _ _ _ _ _ _ Ei) as HC. cbn [tlen tc length] in HC.
  pose proof (jumpE_pos (S P) rho k1 Hr' Hk) as HJ. rewrite EW in HJ.
  pose proof (jump_cells (FE (S P) tE) rho k1 (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk) as HJC.
  rewrite !cellsFN_E in HJC. unfold cE in HJC at 2. rewrite EW in HJC.
  pose proof (digE (S P) (rho - k1)) as DE. rewrite EW in DE.
  rewrite digO, B3, T3', DE in Hd.
  assert (EP0 : P0 = S P) by lia. subst P0.
  rewrite length_app, gapsN_len in C1. cbn [length] in C1.
  pose proof (incOf_eq cs fin kr k1) as EI.
  rewrite N2Z.inj_sub in C2, C3 by lia. rewrite N2Z.inj_mul, nat_N_Z in C2, C3. change (Z.of_N 6) with 6 in C2, C3.
  split; [lia|]. split.
  - rewrite C2.
    replace (pos (enc (phiON (S P) s0)) - (6 * Z.of_N (LpN P) - Z.of_nat ur))
      with (-2 * (pos (enc (phiEN (S P) rho)) - Z.of_N gbc) - 6 * Z.of_N (LpN P)) by lia.
    reflexivity.
  - unfold cO, cE in *. clear - B2 C3 EI HC HJC HP Hgbc T2';lia.
Qed.
Local Open Scope nat_scope.
Theorem childChk_cert P rho gbc ct P' s' uf inc c :
  childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  ChildCertU (S P) (N.to_nat rho) (N.to_nat gbc) P' (N.to_nat s') c (Uout P + Kd P + Z.of_nat uf)%Z (N.to_nat inc).
Proof. intro H. exact (proj1 (childChk_law _ _ _ _ _ _ _ _ _ H)). Qed.
Theorem childChk_run P rho gbc ct P' s' uf inc c lb K0 n G2 g r :
  childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (Kd P + Z.of_nat uf <= Z.of_nat G2 - Uout P)%Z ->
  Z.of_nat g = (Z.of_nat G2 - Uout P - Kd P - Z.of_nat uf)%Z ->
  cfgR (ls lb K0) n (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat gbc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^(c + G2) *> r))
  -[tm]->+ cfgR (ls lb K0) (N.to_nat inc + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  intros H Size Gap. rewrite <- lin3d31_orbit.phiE_N, <- lin3d31_orbit.phiO_N.
  exact (childChk_cert _ _ _ _ _ _ _ _ _ H lb K0 n G2 g r ltac:(lia) ltac:(lia)).
Qed.
Local Open Scope Z_scope.
Lemma gapsN_S q : gapsN (S q) = (6 * LpN (S q))%N :: gapsN q.
Proof. unfold gapsN. rewrite seq_S, rev_app_distr. reflexivity. Qed.
Lemma LpN_Z6 p : 6 * Z.of_N (LpN p) = 2 * 4 ^ Z.of_nat (S p) - 2.
Proof. pose proof (lin3r13_tlaw.LpN_Z p). lia. Qed.
Lemma pow4_SZ n : 4 ^ Z.of_nat (S n) = 4 * 4 ^ Z.of_nat n.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Theorem gfold_gaps q : forall v, 15 * gfold v (gapsN q ++ [6%N]) =
  15 * 4 ^ Z.of_nat (S q) * v - 8 * (4 ^ Z.of_nat (S q)) ^ 2 + 10 * 4 ^ Z.of_nat (S q) - 2.
Proof.
  induction q as [|q IH]; intro v.
  - unfold gapsN. cbn [seq rev map app gfold fold_left]. change (Z.of_N 6) with 6. change (4 ^ Z.of_nat 1) with 4. ring.
  - rewrite gapsN_S. cbn [app gfold fold_left].
    change (fold_left (fun v0 H => 4 * v0 - Z.of_N H) (gapsN q ++ [6%N]) ?w) with (gfold w (gapsN q ++ [6%N])).
    rewrite IH, N2Z.inj_mul. change (Z.of_N 6) with 6. rewrite LpN_Z6, (pow4_SZ (S q)). ring.
Qed.
Theorem csum_gaps q : 3 * csum (gapsN q ++ [6%N]) = 8 * 4 ^ Z.of_nat (S q) + 12 * Z.of_nat q + 4.
Proof.
  induction q as [|q IH]; [reflexivity|].
  rewrite gapsN_S. cbn [app csum fold_right].
  change (fold_right (fun H a => Z.of_N H + 6 + a) 0 (gapsN q ++ [6%N])) with (csum (gapsN q ++ [6%N])).
  rewrite N2Z.inj_mul. change (Z.of_N 6) with 6. pose proof (LpN_Z6 (S q)) as E. rewrite (pow4_SZ (S q)) in *.
  rewrite Nat2Z.inj_succ. lia.
Qed.
Definition FF (P : nat) : Z := 4 ^ Z.of_nat (P + 2).
Theorem child_value P rho gbc ct P' s' uf inc c : childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (s' <= 2 * LpN P')%N ->
  P' = (2 * P + 3)%nat /\
  15 * psi (FO P' tE) s' =
    22 * FF P ^ 2 - 120 * (Z.of_nat P + 3) * (FF P + 1) - 127
    - 30 * FF P * (psi (FE (S P) tE) rho - Z.of_N gbc) - 15 * (Z.of_nat uf - 4) /\
  3 * (Z.of_N inc + cO P' s') = 3 * cE (S P) rho + 3 * Z.of_N gbc + 2 * FF P + 12 * Z.of_nat P + 43 + 3 * Z.of_nat uf.
Proof.
  intros Hc Hs'. destruct (childChk_law _ _ _ _ _ _ _ _ _ Hc) as (_ & HP & Hr' & E1 & E2 & E3).
  split; [exact E1|].
  pose proof (posO P' s' Hs') as HO. pose proof (posE (S P) rho Hr') as HE.
  pose proof (gfold_gaps (P - 1) (-2 * (pos (enc (phiEN (S P) rho)) - Z.of_N gbc) - 6 * Z.of_N (LpN P))) as HG.
  pose proof (csum_gaps (P - 1)) as HS.
  replace (S (P - 1)) with P in HG, HS by lia.
  pose proof (LpN_Z6 P) as HL.
  assert (X16 : FF P = 16 * 4 ^ Z.of_nat P).
  { unfold FF. replace (P + 2)%nat with (S (S P)) by lia. rewrite !pow4_SZ. ring. }
  assert (XP' : 4 ^ Z.of_nat (S P') = 256 * (4 ^ Z.of_nat P * 4 ^ Z.of_nat P)).
  { subst P'. replace (S (2 * P + 3)) with (S (S (S (S (P + P))))) by lia. rewrite !pow4_SZ.
    rewrite Nat2Z.inj_add, Z.pow_add_r by lia. ring. }
  rewrite (pow4_SZ P) in HL. rewrite (pow4_SZ (S P)), (pow4_SZ P) in HE.
  rewrite XP' in HO. rewrite X16. rewrite HL in HG. rewrite HL in E3. rewrite HL in E2.
  replace (Z.of_nat (P - 1)) with (Z.of_nat P - 1) in HS by lia. rewrite Nat2Z.inj_succ in HE.
  set (X := 4 ^ Z.of_nat P) in *. set (v := pos (enc (phiEN (S P) rho))) in *.
  set (g := gfold (-2 * (v - Z.of_N gbc) - (2 * (4 * X) - 2)) (gapsN (P - 1) ++ [6%N])) in *.
  set (pE := psi (FE (S P) tE) rho) in *. set (pO := psi (FO P' tE) s') in *. set (po := pos (enc (phiON P' s'))) in *.
  split; [|(clear - E3 HL HS X;lia)].
  assert (Hv : 3 * v = 3 * pE - 112 * X + 12 * Z.of_nat P + 40) by lia.
  assert (HXv : 3 * (X * v) = 3 * (X * pE) - 112 * (X * X) + 12 * (X * Z.of_nat P) + 40 * X).
  { replace (3 * (X * v)) with (X * (3 * v)) by ring. rewrite Hv. ring. }
  assert (HG' : 15 * g = -30 * (X * v) + 30 * (X * Z.of_N gbc) - 128 * (X * X) + 40 * X - 2).
  { rewrite HG. ring. }
  enough (G : 15 * pO = 5632 * (X * X) - 1920 * (X * Z.of_nat P) - 5760 * X - 120 * Z.of_nat P - 427
                        - 15 * Z.of_nat uf - 480 * (X * pE) + 480 * (X * Z.of_N gbc)) by (rewrite G; ring).
  clear HG Hv HE X16 XP' HS E3 HL. clearbody g po pO pE v.
  generalize dependent (X * v). generalize dependent (X * pE). generalize dependent (X * Z.of_N gbc).
  generalize dependent (X * Z.of_nat P). generalize dependent (X * X). intros. lia.
Qed.
Lemma psiE_cells Pb rho : psi (FE Pb tE) rho = 3 * Z.of_N rho - cE Pb rho.
Proof. unfold psi. rewrite cellsFN_E. reflexivity. Qed.
Lemma psiO_cells q s : psi (FO q tE) s = 3 * Z.of_N s - cO q s.
Proof. unfold psi. rewrite cellsFN_O. reflexivity. Qed.
