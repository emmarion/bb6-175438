From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d26_debris.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake lin3e51_wakef lin3e51_vb lin3e90_dig lin3e93_frz lin3e93_sweep lin3s3_fdesc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition bandE (q e : nat) : Prop :=
  polyL q + 12 * q <= 2 * e /\ (e + 12 <= 3 * Lp q \/ (3 * Lp q + 5 * q <= e /\ e + 11 <= 6 * Lp q)) /\ e mod 4 = 3.
Definition gapYn (q P1 e : nat) : Z := (Z.of_nat (6 * Lp P1) - 2 * Z.of_nat e - 18 - 2 * Z.of_nat q - cwx (S q))%Z.
Definition tbeh (q P1 e g : nat) (r : side) : side :=
  mk6 *> [S0]^^(3 * e + 20) *> fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r).
Lemma Lp_mod4 q : 1 <= q -> exists a, Lp q = 4 * a + 1.
Proof. destruct q as [|q]; intro H; [lia|]. exists (Lp q). reflexivity. Qed.
Lemma cellsW_ub w : (N.to_nat (cellsW w) <= 3 * length w).
Proof.
  pose proof (rl_regP [] w eq_refl) as R. unfold regP in R. rewrite rl_enc in R. cbn [app length dsum hc] in R.
  rewrite lin3d14_kappa.dsum_app, length_app, lin3d14_kappa.dg_len' in R. cbn [dsum length] in R. pose proof (dsum_dg_le w). lia.
Qed.
Lemma cwx_ub q : (0 <= cwx q <= 3 * Z.of_nat q)%Z.
Proof. unfold cwx. pose proof (cellsW_ub (blk q (Lp q - 1))) as H. rewrite blk_len in H. lia. Qed.
Theorem small_life q P1 e r1 g : 2 <= q -> q + 1 <= P1 -> bandE q e ->
  r1 + clO q (2 * Lp q - 2) = e + 4 * q + 9 ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO q (2 * Lp q - 2))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (repeat Tp (3 * e + 21)) (fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r)).
Proof.
  intros Hq HP (B1 & B2 & B3) Hr l K r.
  pose proof (Lp_ge5 q ltac:(lia)) as H5. destruct (Lp_mod4 q ltac:(lia)) as (a4 & E4).
  assert (HLP : 4 * Lp q + 1 <= Lp P1).
  { clear -HP. induction HP as [|P HP IH]; [replace (q + 1) with (S q) by lia; cbn [Lp]; lia|]. cbn [Lp]. lia. }
  pose proof (cwx_ub (S q)) as CX.
  assert (E0 : enc (phiO q (2 * Lp q - 2)) = regP [0] (blk q (Lp q - 3))).
  { unfold phiO. replace (2 * Lp q - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp q - 2 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp q - 2 - Lp q - 1) with (Lp q - 3) by lia. reflexivity. }
  assert (E1 : enc (phiO q (Lp q)) = regP [1] (blk q (Lp q - 1))).
  { unfold phiO. replace (Lp q =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite Nat.leb_refl. reflexivity. }
  pose proof (ew_blk q (Lp q - 3) ltac:(lia)) as W0. pose proof (ew_blk q (Lp q - 1) ltac:(lia)) as W1.
  pose proof (rl_regP [0] (blk q (Lp q - 3)) eq_refl) as C0. pose proof (rl_regP [1] (blk q (Lp q - 1)) eq_refl) as C1.
  rewrite blk_len in C0, C1. cbn [hc] in C0, C1.
  pose proof (cellsW_ub (blk q (Lp q - 1))) as U1. rewrite blk_len in U1.
  unfold clO in Hr. rewrite E0, C0 in Hr.
  set (w0 := blk q (Lp q - 3)) in *. set (w1 := blk q (Lp q - 1)) in *.
  set (Iv := (3 * Z.of_nat (Lp q) - 7 - Z.of_nat e)%Z).
  assert (P4 : (p4 (S q) = 3 * Z.of_nat (Lp q) + 1)%Z) by apply p4_Lp.
  assert (P4' : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
  assert (HB : bres Iv = 3).
  { unfold bres, Iv. pose proof (Nat.div_mod_eq e 4) as D. rewrite B3 in D. rewrite E4.
    replace (- (3 * Z.of_nat (4 * a4 + 1) - 7 - Z.of_nat e))%Z with (3 + (Z.of_nat (e / 4) + 1 - 3 * Z.of_nat a4) * 4)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (EY : gfrz (S q) (-2 * Iv - 4 + 8 * p4 q - Z.of_nat (6 * Lp P1)) = gapYn q P1 e) by (unfold gfrz, gapYn, Iv; lia).
  destruct B2 as [B2|[B2 B2']].
  -
    assert (HR : Rep (KE, [0], q, Iv) w0 (N.of_nat r1)).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w0 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. cbn [hv]. lia. }
    destruct (wake_refreeze 0 q Iv w0 (N.of_nat r1) P1 g Hq ltac:(lia) HR HB ltac:(unfold Iv; lia) ltac:(unfold Iv; lia)
                ltac:(lia) ltac:(unfold Iv; lia) ltac:(cbv zeta; rewrite EY; unfold gapYn; lia) l K 2 r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [0] w0 ltac:(discriminate) eq_refl) in QZ. unfold w0 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 21) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate. rewrite <- E0 in R. exact R.
  -
    set (F := FO q tE). assert (HF : famOK F) by (left; reflexivity).
    pose proof (usedF_eq F (2 * Lp q - 2) (Lp q - 2) HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as U.
    replace (2 * Lp q - 2 - (Lp q - 2)) with (Lp q) in U by lia.
    unfold cellsF, encF in U. cbn [F phiF fst snd tlen tc length] in U. rewrite E0, E1, C0, C1 in U.
    set (u := usedF F (2 * Lp q - 2) (Lp q - 2)) in *.
    assert (HR : Rep (KE, [1], q, Iv) w1 (N.of_nat (r1 - u))).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w1 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. replace (length w1) with q by (symmetry; apply blk_len). rewrite <- p4_eq, P4. cbn [hv]. lia. }
    destruct (phi_jump F (2 * Lp q - 2) (Lp q - 2) (r1 - u) (ls l K) 2 (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) HF ltac:(cbn [maxS F]; lia) ltac:(lia))
      as (t & _ & RJ).
    replace (2 * Lp q - 2 - (Lp q - 2)) with (Lp q) in RJ by lia. cbn [F phiF fst snd] in RJ. fold u in RJ.
    replace (u + (r1 - u)) with r1 in RJ by lia. rewrite E1 in RJ.
    destruct (wake_refreeze 1 q Iv w1 (N.of_nat (r1 - u)) P1 g Hq ltac:(lia) HR HB ltac:(unfold Iv; lia) ltac:(unfold Iv; lia)
                ltac:(lia) ltac:(unfold Iv; lia) ltac:(cbv zeta; rewrite EY; unfold gapYn; lia) l K (3 * (Lp q - 2) + 2) r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [1] w1 ltac:(discriminate) eq_refl) in QZ. unfold w1 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 21) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate.
    eapply evstep_trans; [exact (without_counter _ _ _ _ RJ)|exact R].
Qed.
Section Tight.
Variables (q P1 : nat) (Y : list rt).
Hypothesis Hq : 2 <= q.
Hypothesis HP : q + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO (S q) (2 * Lp (S q) - 2)).
Variables e g1 g : nat.
Hypothesis HE : bandE q e.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = e + 6 * Lp (S q) + 4 * q + 15.
Lemma life_walkT D l m r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp (S q) - 3) *> tbeh q P1 e g r).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  pose proof (Lp_ge5 (S q) ltac:(lia)) as HL. pose proof (Lp_ge5 q ltac:(lia)) as HL1.
  destruct (conjO (S q) (2 * Lp (S q) - 2) tE (or_introl eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp (S q) - 2 - 1) with (2 * Lp (S q) - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  destruct (conjO q (2 * Lp q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp q - 1 - 1) with (2 * Lp q - 2) in Hc1 by lia.
  assert (Hc1' : roundT (enc (phiO (S q - 1) (2 * Lp (S q - 1) - 1))) tE = Some (enc (phiO (S q - 1) (2 * Lp (S q - 1) - 2)), tE, c1))
    by (replace (S q - 1) with q by lia; exact Hc1).
  pose proof (level_cost_s (S q) (2 * Lp (S q) - 3) c1 ltac:(lia) ltac:(lia) Hc1') as LC.
  replace (S q - 1) with q in LC by lia.
  pose proof (clO_le q (2 * Lp q - 2)) as BD. pose proof (Lp_ge q) as HG.
  set (b := usedF (FO (S q) tE) (2 * Lp (S q) - 3) (2 * Lp (S q) - 3) + usedEnd (FO (S q) tE) + c1) in *.
  assert (PB : 9 * q + 13 <= e).
  { destruct HE as (B1 & _). unfold polyL in B1. assert (5 * q + 8 <= mf q) by (unfold mf; nia). lia. }
  set (r1 := e + 4 * q + 9 - clO q (2 * Lp q - 2)).
  assert (Hr1 : r1 + clO q (2 * Lp q - 2) = e + 4 * q + 9) by (unfold r1; lia).
  unfold clO in LC at 1.
  assert (EN : g1 = c0 + (b + r1)) by lia.
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, (zeros_add c0 (b + r1)).
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stk D)) 2) Y tE _ tE c0 _ Hc0)|].
  destruct (fstep (S q) tE (2 * Lp (S q) - 3) 2 (b + r1) (ls (base l m) (stk D)) (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) _ _ c1
              (or_introl eq_refl) ltac:(lia) ltac:(lia) Hc1' ltac:(fold b; lia)) as (_ & _ & R1).
  fold b in R1. replace (S q - 1) with q in R1 by lia. replace (b + r1 - b) with r1 in R1 by lia.
  eapply evstep_trans; [exact R1|].
  rewrite <- lin3d26_debris.ls_app'.
  eapply evstep_trans; [exact (small_life q P1 e r1 g Hq HP HE Hr1 (base l m) _ r)|].
  replace (6 + 3 * (2 * Lp (S q) - 3) + 2) with (S (S (S (6 * Lp (S q) - 4)))) by lia.
  replace (3 * e + 21) with (S (3 * e + 20)) by lia.
  assert (HW : walk ([2; S (S (S (6 * Lp (S q) - 4)))] ++ stk D) (repeat Tp (S (3 * e + 20))) =
               Some (enc (inc_head D) ++ repeat Tp (6 * Lp (S q) - 4) ++ T1 :: T0 :: repeat Tp (3 * e + 20))).
  { cbn [app walk nz andb Nat.leb repeat]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc].
  rewrite <- (app_nil_r (repeat Tp (3 * e + 20))), rs_repP. cbn [rs].
  unfold tbeh.
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> ?x) with (S0 >> mk6 *> x).
  rewrite zeros_S. replace (S (6 * Lp (S q) - 4)) with (6 * Lp (S q) - 3) by lia. apply evstep_refl.
Qed.
Lemma wake_touchT D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp (S q) - 3) *> tbeh q P1 e g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walkT (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End Tight.
