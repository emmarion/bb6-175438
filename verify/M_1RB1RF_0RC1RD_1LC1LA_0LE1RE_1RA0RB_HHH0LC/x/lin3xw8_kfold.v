(* lin3xw8_kfold (lin3xw8, 2026-12-25): THE LADDER ON THE SIDE K1 AS A FOLD OF BOTH WORDS, ANY ODD e (inner residue 1 or 3), small register at any level w <= p - 1, StepB.
   k1_motion is lin3xw2_kfold.k_motion with the test k1B (e odd) in place of kB (e = 3 mod 4); kN, kM, ladE, ladX, ladR, ladY as there.
   small_life3R: lin3xw2_wake.small_life3 for odd e (the same one branch as lin3xw8_life.small_lifeR).
   touch3R: lin3xw2_wake.touch3 for odd e (rung w = p - 1, the small register dies on its own level).
   The motion holds for every odd e.  The register MARGIN (lin3xw8_kmarg) branches at w = p - 1: there the first blank 3e + 17 leaves a KE register of residue
   2 (e = 1 mod 4) in front of the refrozen word, a case the register library does not treat (vfrzA asks residue 0 or odd).
   No level, no route, no register margin.  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e111_marg lin3d31_child lin3e106_cons lin3e136_gap lin3xi3_cell.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3c2_coll lin3e15_psi lin3e17_any lin3e82_tok lin3e88_dec lin3e90_dig.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep.
From L3 Require Import lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter.
From L3 Require Import lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold.
From L3 Require lin3f79_base.
From L3 Require Import lin3e51_blife lin3e51_vbf lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e107_frzv lin3e126_frz2 lin3e126_foldz lin3xw2_touch lin3xw2_wake lin3xw2_tail lin3xw2_fold.

From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake lin3e51_wakef lin3e51_vb lin3e90_dig lin3e93_frz lin3e93_sweep lin3s3_fdesc.
From L3 Require Import lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_sweep lin3e107_frzv.
From L3 Require lin3d26_debris.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3xw2_kfold lin3xw8_life lin3xw8_lad.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem small_life3R q P1 e r1 g : 2 <= q -> q + 1 <= P1 -> bandR q e ->
  r1 + clO q (2 * Lp q - 3) = e + 4 * q + 6 ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO q (2 * Lp q - 3))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (repeat Tp (3 * e + 18)) (fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r)).
Proof.
  intros Hq HP (B1 & B2 & B3) Hr l K r.
  pose proof (Lp_ge5 q ltac:(lia)) as H5. destruct (Lp_mod4 q ltac:(lia)) as (a4 & E4).
  assert (HLP : 4 * Lp q + 1 <= Lp P1).
  { clear -HP. induction HP as [|P HP IH]; [replace (q + 1) with (S q) by lia; cbn [Lp]; lia|]. cbn [Lp]. lia. }
  pose proof (cwx_ub (S q)) as CX.
  assert (E0 : enc (phiO q (2 * Lp q - 3)) = regP [0] (blk q (Lp q - 4))).
  { unfold phiO. replace (2 * Lp q - 3 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp q - 3 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp q - 3 - Lp q - 1) with (Lp q - 4) by lia. reflexivity. }
  assert (E1 : enc (phiO q (Lp q)) = regP [1] (blk q (Lp q - 1))).
  { unfold phiO. replace (Lp q =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite Nat.leb_refl. reflexivity. }
  pose proof (ew_blk q (Lp q - 4) ltac:(lia)) as W0. pose proof (ew_blk q (Lp q - 1) ltac:(lia)) as W1.
  pose proof (rl_regP [0] (blk q (Lp q - 4)) eq_refl) as C0. pose proof (rl_regP [1] (blk q (Lp q - 1)) eq_refl) as C1.
  rewrite blk_len in C0, C1. cbn [hc] in C0, C1.
  pose proof (cellsW_ub (blk q (Lp q - 1))) as U1. rewrite blk_len in U1.
  unfold clO in Hr. rewrite E0, C0 in Hr.
  set (w0 := blk q (Lp q - 4)) in *. set (w1 := blk q (Lp q - 1)) in *.
  set (Iv := (3 * Z.of_nat (Lp q) - 7 - Z.of_nat e)%Z).
  assert (P4 : (p4 (S q) = 3 * Z.of_nat (Lp q) + 1)%Z) by apply p4_Lp.
  assert (P4' : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
  assert (Eb : bres Iv = e mod 4).
  { unfold bres, Iv. pose proof (Nat.div_mod_eq e 4) as D. pose proof (Nat.mod_upper_bound e 4 ltac:(lia)) as Dm. rewrite E4.
    replace (- (3 * Z.of_nat (4 * a4 + 1) - 7 - Z.of_nat e))%Z with (Z.of_nat (e mod 4) + (Z.of_nat (e / 4) + 1 - 3 * Z.of_nat a4) * 4)%Z by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  assert (HB : bres Iv = 1 \/ bres Iv = 3) by (rewrite Eb; exact (bandR_res q e (conj B1 (conj B2 B3)))).
  pose proof (Nat.div_mod_eq e 4) as D4. pose proof (Nat.mod_upper_bound e 4 ltac:(lia)) as M4.
  assert (EY : gfrz (S q) (-2 * Iv - 4 + 8 * p4 q - Z.of_nat (6 * Lp P1)) = gapYn q P1 e) by (unfold gfrz, gapYn, Iv; lia).
  destruct B2 as [B2|[B2 B2']].
  -
    assert (HR : Rep (KE, [0], q, Iv) w0 (N.of_nat r1)).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w0 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. cbn [hv]. lia. }
    destruct (wake_refreezeR 0 q Iv w0 (N.of_nat r1) P1 g Hq ltac:(lia) HR HB ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; lia) ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; lia)
                ltac:(lia) ltac:(unfold Iv; lia) ltac:(cbv zeta; rewrite EY; unfold gapYn; lia) l K 2 r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [0] w0 ltac:(discriminate) eq_refl) in QZ. unfold w0 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 18) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate. rewrite <- E0 in R. exact R.
  -
    set (F := FO q tE). assert (HF : famOK F) by (left; reflexivity).
    pose proof (usedF_eq F (2 * Lp q - 3) (Lp q - 3) HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as U.
    replace (2 * Lp q - 3 - (Lp q - 3)) with (Lp q) in U by lia.
    unfold cellsF, encF in U. cbn [F phiF fst snd tlen tc length] in U. rewrite E0, E1, C0, C1 in U.
    set (u := usedF F (2 * Lp q - 3) (Lp q - 3)) in *.
    assert (HR : Rep (KE, [1], q, Iv) w1 (N.of_nat (r1 - u))).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w1 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. replace (length w1) with q by (symmetry; apply blk_len). rewrite <- p4_eq, P4. cbn [hv]. lia. }
    destruct (phi_jump F (2 * Lp q - 3) (Lp q - 3) (r1 - u) (ls l K) 2 (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) HF ltac:(cbn [maxS F]; lia) ltac:(lia))
      as (t & _ & RJ).
    replace (2 * Lp q - 3 - (Lp q - 3)) with (Lp q) in RJ by lia. cbn [F phiF fst snd] in RJ. fold u in RJ.
    replace (u + (r1 - u)) with r1 in RJ by lia. rewrite E1 in RJ.
    destruct (wake_refreezeR 1 q Iv w1 (N.of_nat (r1 - u)) P1 g Hq ltac:(lia) HR HB ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; lia) ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; lia)
                ltac:(lia) ltac:(unfold Iv; lia) ltac:(cbv zeta; rewrite EY; unfold gapYn; lia) l K (3 * (Lp q - 3) + 2) r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [1] w1 ltac:(discriminate) eq_refl) in QZ. unfold w1 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 18) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate.
    eapply evstep_trans; [exact (without_counter _ _ _ _ RJ)|exact R].
Qed.
Section Rung1R.
Variables (q P1 e g : nat) (Y : list rt).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandR q e.
Hypothesis HP : q + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO q (2 * Lp q - 2)).
Variable g1 : nat.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = e + 4 * q + 9.
Lemma life_walk3R D l m r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(3 * e + 17) *> lin3xs8_lad.lend q P1 e g r).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  pose proof (Lp_ge5 q ltac:(lia)) as HL.
  destruct (conjO q (2 * Lp q - 2) tE (or_introl eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp q - 2 - 1) with (2 * Lp q - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  pose proof (clO_le q (2 * Lp q - 3)) as BD. unfold clO in BD.
  assert (PB : 9 * q + 13 <= e).
  { destruct HE as (B1 & _). unfold polyL in B1. assert (5 * q + 8 <= mf q) by (unfold mf; nia). lia. }
  set (r1 := g1 - c0). assert (EN : g1 = c0 + r1) by (unfold r1; lia).
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stk D)) 2) Y tE _ tE c0 _ Hc0)|].
  eapply evstep_trans; [exact (small_life3R q P1 e r1 g Hq HP HE ltac:(unfold clO, r1; lia) (base l m) (stk D) r)|].
  replace (3 * e + 18) with (S (3 * e + 17)) by lia.
  assert (HW : walk (stk D) (repeat Tp (S (3 * e + 17))) = Some (enc (inc_head D) ++ repeat Tp (3 * e + 17))).
  { cbn [repeat]. rewrite walk_stk by (try exact HD; reflexivity). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app. rewrite <- (app_nil_r (repeat Tp (3 * e + 17))), rs_repP. cbn [rs]. apply evstep_refl.
Qed.
Lemma touch3R D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(3 * e + 17) *> lin3xs8_lad.lend q P1 e g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walk3R (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End Rung1R.
Local Opaque p4 lin3e111_marg.BQ vmk vend vtrain vfrzN vfrzA.
Definition k1B (p w : nat) (g1 : N) : bool :=
  let e := ladE p w g1 in let L := LpN w in let qz := N.of_nat w in
  (Nat.leb 2 w && Nat.leb (S w) p && N.leb (bneedG p) (g1 + 8 * L) && N.leb (N.of_nat (polyL w) + 12 * qz) (2 * e)
   && (N.leb (e + 12) (3 * L) || (N.leb (3 * L + 5 * qz) e && N.leb (e + 11) (6 * L))) && N.eqb (e mod 2) 1)%bool.
Lemma k1B_ok p w g1 : k1B p w g1 = true ->
  (2 <= w /\ S w <= p) /\ bandR w (N.to_nat (ladE p w g1)) /\ (g1 + 8 * LpN w = ladE p w g1 + bneedG p)%N.
Proof.
  unfold k1B. cbv zeta. intro H. repeat (apply andb_true_iff in H as [H ?]).
  apply Nat.leb_le in H. apply Nat.leb_le in H4. apply N.leb_le in H3, H2. apply N.eqb_eq in H0.
  assert (E : (g1 + 8 * LpN w = ladE p w g1 + bneedG p)%N) by (unfold ladE; lia).
  split; [exact (conj H H4)|]. split; [|exact E]. unfold bandR. pose proof (LpN_eq w) as EL. generalize dependent (ladE p w g1). intros e. intros.
  assert (E4 : N.to_nat e mod 2 = 1) by (change 2 with (N.to_nat 2) at 1; rewrite <- N2Nat.inj_mod, H0; reflexivity).
  generalize dependent (polyL w). intros pol. intros. split; [clear - H2; lia|]. split; [|exact E4].
  apply orb_true_iff in H1 as [H1|H1]; [left; apply N.leb_le in H1; lia|right].
  apply andb_true_iff in H1 as [A B]. apply N.leb_le in A, B. lia.
Qed.
Lemma k1Y_eq p w g1 : k1B p w g1 = true -> (0 <= Z.of_N (6 * LpN (p + 1)) - Z.of_N (8 * LpN w) - 2 * Z.of_N (ladE p w g1) - 20)%Z /\
  Z.to_nat (gapYn w (p + 1) (N.to_nat (ladE p w g1))) = N.to_nat (ladY p w g1).
Proof.
  intro H. destruct (k1B_ok p w g1 H) as ((Hw & Hp) & (B1 & B2 & B3) & _). destruct (deep_L w (p - w)) as (l3 & L1 & L2). replace (w + (p - w)) with p in * by lia.
  pose proof (cwx_fzcl w ltac:(lia)) as C. pose proof (frz_room0 w) as R.
  assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
  pose proof (Lp_ge5 w ltac:(lia)) as H5.
  pose proof (LpN_eq (p + 1)) as E1. pose proof (LpN_eq w) as E2.
  split; [lia|]. unfold gapYn, ladY, ladR, bnE. lia.
Qed.
Lemma k1_behind p w g1 g r : k1B p w g1 = true ->
  lnxt w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) (p - 1 - w) r = tailO (kM p w g1) w (ladY p w g1) (p + 1) g r.
Proof.
  intro CB. destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & _). destruct (k1Y_eq p w g1 CB) as (_ & EY). unfold kM.
  destruct (Nat.eqb (S w) p) eqn:E.
  - apply Nat.eqb_eq in E. replace (p - 1 - w) with 0 by lia. cbn [lnxt]. unfold lend, tailO. cbn [List.map trainR]. rewrite EY. reflexivity.
  - apply Nat.eqb_neq in E. replace (p - 1 - w) with (S (p - 2 - w)) by lia. cbn [lnxt]. rewrite lbeh_train. unfold tailO.
    rewrite List.map_app, lin3d31_child.trainR_app. cbn [List.map trainR]. unfold tbeh. rewrite EY.
    replace (N.to_nat (ladX p w g1)) with (3 * N.to_nat (ladE p w g1) + 20) by (unfold ladX; lia). reflexivity.
Qed.
Definition vk1R (s : sst) (p w : nat) (g1 g2 : N) : option sst :=
  if (k1B p w g1 && N.leb (bnE (p + 1)) g2)%bool then
  match vfk s (kN p w g1) with None => None | Some a => vtl a (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1)) end
  else None.
Theorem k1_first s p w g1 g2 a : k1B p w g1 = true -> (bnE (p + 1) <= g2)%N -> vfk s (kN p w g1) = Some a ->
  First s (ladO p g1 g2) (ladL p g1 g2) (tailO (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1))) (tailC (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1))) a.
Proof.
  intros CB CG HV. destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & HE & Eg). destruct (k1Y_eq p w g1 CB) as (PY & _).
  set (g := (g2 - bnE (p + 1))%N).
  assert (G2 : N.to_nat g2 = Nfz (p + 1) + N.to_nat g) by (unfold g, bnE in *; lia).
  destruct (lin3xw2_fold.tailO_list (kM p w g1) w (ladY p w g1) (p + 1) g) as (Mb & EB & LB).
  set (Mo := fzBL p (N.to_nat g1) ++ fzBL (p + 1) (N.to_nat g2)).
  assert (EO : forall r, ladO p g1 g2 r = Mo *> r) by (intro r; unfold ladO, Mo; rewrite Str_app_assoc, <- !fzB_L; reflexivity).
  assert (LO : ladL p g1 g2 = length Mo) by (unfold ladL, Mo; rewrite length_app; reflexivity).
  rewrite LO, <- LB. destruct (deep_L w (p - 1 - w)) as (l3 & L1 & L2). replace (w + (p - 1 - w)) with (p - 1) in L1 by lia.
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  assert (HN : N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9).
  { pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
    pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. unfold clO in BD. rewrite <- EY in BD. cbn [rl rtl] in BD.
    pose proof (lin3e51_blife.Lp_ge (p - 1)). unfold bneedG. rewrite LpF_eq, LpN_eq. cbn [rl rtl]. lia. }
  assert (ELp : Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  pose proof (LpN_eq w) as Zw. pose proof (LpN_eq (p - 1)) as Zp. pose proof (Lp_ge5 (p - 1) ltac:(lia)) as H5.
  assert (EX : N.to_nat (kN p w g1) = 3 * N.to_nat (ladE p w g1) + 20 /\ p - 1 - w = 0 \/ N.to_nat (kN p w g1) = 6 * Lp (p - 1) /\ 1 <= p - 1 - w).
  { unfold kN. destruct (Nat.eqb (S w) p) eqn:E; [left; apply Nat.eqb_eq in E|right; apply Nat.eqb_neq in E]; [unfold ladX; lia|lia]. }
  apply (vfk_first s (kN p w g1) Y (fun r => [S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(N.to_nat g2) *> r)) _ _ Mo Mb a EO EB); [| | |lia|exact HV].
  - intro r. unfold ladO, fzB, fzV. rewrite EF. reflexivity.
  - intros D K3 l n r HS. rewrite <- (k1_behind p w g1 g r CB). rewrite G2. destruct EX as [(-> & I0)|(-> & I1)].
    + rewrite I0. cbn [lnxt]. replace (3 * N.to_nat (ladE p w g1) + 20 - 3) with (3 * N.to_nat (ladE p w g1) + 17) by lia.
      assert (Ep : p - 1 = w) by lia. rewrite Ep in *.
      apply (touch3R w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) Y Hw HE ltac:(lia) EY (N.to_nat g1)); [lia|exact HS].
    + set (i := p - 2 - w). assert (Ei : p - 1 - w = S i) by (unfold i; lia). rewrite Ei. cbn [lnxt].
      assert (E2 : S (w + i) = p - 1) by (unfold i; lia). rewrite <- E2.
      apply (wake_touchLR w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) Hw HE i Y ltac:(lia) ltac:(rewrite E2; exact EY) (N.to_nat g1)); [|exact HS].
      assert (EL : Lp (p - 1) = 4 * Lp (w + i) + 1) by (rewrite <- E2; reflexivity).
      rewrite E2. pose proof (lin3xs8_lad.grow_i w Hw i) as GI. unfold lin3xs8_lad.E. clear - Eg HN Zw EL GI E2 Ei. lia.
  - unfold Mo. rewrite length_app, G2, (word_cells (p + 1) (N.to_nat g) ltac:(lia)), LB. unfold tailC.
    pose proof (frz_room0 w) as F2. pose proof (LpN_eq (p + 1)) as Z2.
    assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
    assert (BD : rl (T1 :: fzr p) <= 9 * p + 13).
    { pose proof (clO_le p (2 * Lp p - 1)) as BD. unfold clO in BD. rewrite <- fzr_eq in BD. cbn [rl rtl] in *. lia. }
    assert (PB : 9 * w + 13 <= N.to_nat (ladE p w g1)).
    { destruct HE as (B1 & _). unfold polyL in B1. assert (5 * w + 8 <= mf w) by (unfold mf; nia). lia. }
    destruct HE as (_ & HE & _). pose proof (lin3e51_blife.Lp_ge (p - 1)) as LG.
    unfold ladY, ladR, bnE in *. unfold fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *.
    generalize dependent (ladE p w g1). intros e. intros. generalize dependent (N.to_nat (kN p w g1)). intros.
    clear EB EO HV CB EY EF. clear LO LB. clearbody g. destruct EX as [(EX & I0)|(EX & I0)]; [assert (l3 = 0) by (replace (p - 1) with w in L1 by lia; lia)|]; lia.
Qed.
Theorem k1_motion s p w g1 g2 t : vk1R s p w g1 g2 = Some t -> StepB s (ladO p g1 g2) (ladL p g1 g2) t.
Proof.
  unfold vk1R. intro H.
  destruct (k1B p w g1 && N.leb (bnE (p + 1)) g2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CG]. apply N.leb_le in CG.
  destruct (vfk s _) as [a|] eqn:E1; [|discriminate].
  pose proof (k1_first s p w g1 g2 a CB CG E1) as F1.
  pose proof (first_join _ _ _ _ _ _ _ F1 (vtl_okL _ _ _ _ _ _ _ H)) as SL.
  destruct (vtl_split _ _ _ _ _ _ _ H) as (u & v & S1 & RK & E6 & E7).
  split; [|exact SL]. split; [exact (lin3f79_base.StepOKL_weak _ _ _ _ SL)|]. intro A.
  assert (U : valid u).
  { destruct A as (W & G & R). destruct (F1 W G R) as (R1 & _). destruct (R1 0inf 0 0inf) as (W1 & G1 & n1 & HR1 & _).
    destruct (S1 W1 G1 HR1 0inf 0 0inf) as (W2 & G2 & n2 & HR2 & _). exists W2, G2. exact HR2. }
  pose proof (train_rank _ _ _ E6) as T6. rewrite dtsN_length in T6. pose proof (end_rank _ _ _ _ E7) as T7.
  assert (WK : rank s <= rank a /\ canStart s).
  { clear -E1. destruct s as [[[k hd] q] I]. unfold vfk in E1. destruct k; try discriminate E1.
    destruct (Nat.even (bres I)); [|discriminate]. unfold fz2 in E1; cbv zeta in E1. split.
    - destruct hd as [|x [|y hd]]; price_branches E1.
    - destruct hd as [|x [|y hd]]; lower_cases E1. }
  destruct WK as (WK & FL). destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & HE & Eg).
  assert (WP : (Z.of_nat (ladL p g1 g2) <= 68 * p4 (p + 1) + Z.of_N (g2 - bnE (p + 1)))%Z).
  { pose proof (cell_rate p) as C1. pose proof (cell_rate (p + 1)) as C2.
    assert (P1 : p4 (p + 1) = (4 * p4 p)%Z) by (replace (p + 1) with (S p) by lia; apply lin3e105_skel.p4S'). pose proof (p4_pos p) as P0.
    pose proof (frz_room0 (p + 1)) as HN. pose proof (lin3e106_cons.rl_fz p) as HF.
    assert (Hg1 : N.to_nat g1 <= 8 * Lp p + 4 * p + 12).
    { destruct HE as (_ & HE & _). pose proof (LpN_eq w). pose proof (LpN_eq (p - 1)). unfold bneedG in Eg. rewrite LpF_eq in Eg.
      assert (Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
      generalize dependent (ladE p w g1). intros. lia. }
    unfold ladL, fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
  exact (frozen_cost s (p + 1) (g2 - bnE (p + 1))%N _ v t A FL ltac:(lia) ltac:(lia) ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E6) E7) WP).
Qed.
