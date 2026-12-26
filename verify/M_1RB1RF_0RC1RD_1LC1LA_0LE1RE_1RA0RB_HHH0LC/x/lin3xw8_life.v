(* lin3xw8_life (lin3xw8, 2026-12-25): THE WAKE AND REFREEZE WITH THE INNER RESIDUE A PARAMETER.
   wake_refreezeR : lin3w58_life.wake_refreeze for bres Iv = 1 or 3 (there 3 only).  The proof branches at ONE place: the register meets the frozen word
                    after 1 or 3 blanks, lin3e93_frz.frozen_tE_g1_law_hd or frozen_tE_g3_law_hd; both give Eh Z + c = -2 (Eh X - b) - 4 + 8 4^q = -2 Iv - 4 + 8 4^q, the same number.
                    The bound asks 2 more cells than wake_refreeze (the g1 law costs 14 where g3 costs 10).
   small_lifeR    : lin3w58_desc.small_life for any ODD e (bandR; bandE asks e mod 4 = 3).  The inner residue of the small register is e mod 4; nothing else changes.
   No level, no route, no register margin.  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d26_debris.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake lin3e51_wakef lin3e51_vb lin3e90_dig lin3e93_frz lin3e93_sweep lin3s3_fdesc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life lin3w58_desc.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_val lin3e17_any lin3e82_word lin3e51_wakef lin3e93_frz lin3e93_sweep lin3e107_cons lin3e107_cfold lin3e136_frz lin3e98_frz0 lin3w58_life lin3w58_desc.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition bandR (q e : nat) : Prop :=
  polyL q + 12 * q <= 2 * e /\ (e + 12 <= 3 * Lp q \/ (3 * Lp q + 5 * q <= e /\ e + 11 <= 6 * Lp q)) /\ e mod 2 = 1.
Lemma bandE_R q e : bandE q e -> bandR q e.
Proof. intros (A & B & C). split;[exact A|]. split;[exact B|]. pose proof (Nat.div_mod_eq e 4). pose proof (Nat.div_mod_eq e 2). pose proof (Nat.mod_upper_bound e 2 ltac:(lia)). lia. Qed.
Lemma bandR_res q e : bandR q e -> e mod 4 = 1 \/ e mod 4 = 3.
Proof. intros (_ & _ & C). pose proof (Nat.div_mod_eq e 4). pose proof (Nat.div_mod_eq e 2). pose proof (Nat.mod_upper_bound e 4 ltac:(lia)). lia. Qed.
(* the one branch: the frozen word after b = 1 or 3 blanks *)
Lemma frozen_odd P1 g h X b : 1 <= P1 -> b = 1 \/ b = 3 -> h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 14 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp P1 ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - Z.of_nat b) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^b *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp P1 - c) *> fbehind P1 g r).
Proof.
  intros HP Hb Hh HE HS HR. destruct Hb as [->| ->].
  - exact (frozen_tE_g1_law_hd P1 HP (Nfz P1) g (frz_room0 P1) h X Hh ltac:(lia) HS HR).
  - exact (frozen_tE_g3_law_hd P1 HP (Nfz P1) g (frz_room0 P1) h X Hh HE ltac:(lia) HR).
Qed.
Theorem wake_refreezeR h q Iv W G P1 g : 2 <= q -> 1 <= P1 -> Rep (KE, [h], q, Iv) W G -> bres Iv = 1 \/ bres Iv = 3 ->
  let L := lval [h] q Iv in let F := (-2 * Iv - 4 + 8 * p4 q)%Z in let I1 := (F - Z.of_nat (6 * Lp P1))%Z in
  (8 <= L)%Z -> (2 * L + Z.of_nat (polyL q) + 2 <= 8 * p4 q * (Z.of_nat h + 1))%Z ->
  polyL q + 12 * S q <= 6 * Lp P1 -> (Z.of_nat (polyL q + 12 * S q) <= F)%Z -> (0 <= gfrz (S q) I1)%Z ->
  forall l K n r, exists Zc,
    cfgK KE [h] W (ls l K) n ([S0]^^(N.to_nat G) *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB q ([S0]^^(Z.to_nat (gfrz (S q) I1)) *> fbehind P1 g r)) /\
    (Z.of_nat Zc = Z.of_nat (n + cl KE [h] W + N.to_nat G) + F - 4 * Z.of_nat q - 2)%Z.
Proof.
  intros Hq HP HR HB L F I1 HL HU HM HF HY l K n r.
  assert (Hh : h <= 1) by (destruct HR as (_ & _ & HH & _); cbn [hok] in HH; apply Nat.leb_le; exact HH).
  destruct (landingC KE [h] q Iv W G HR ltac:(unfold L in HL; lia)) as (X & HXne & LX & EX & EL & R). fold L in EL.
  unfold polyL in *. rewrite ?p4_eq in *.
  destruct (frozen_odd P1 g h X (bres Iv) HP HB Hh ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
    as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
  rewrite LX in *.
  assert (HR1 : Rep (KE, [], S q, I1) Z (N.of_nat (6 * Lp P1 - c))).
  { split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|]. unfold I1, F in *. rewrite ?p4_eq in *. lia. }
  destruct (R (ls l K) n (fzB P1 ([S0]^^(Nfz P1 + g) *> r))) as (n' & R' & Q').
  destruct (freeze_P KE (S q) I1 Z (N.of_nat (6 * Lp P1 - c)) ltac:(discriminate) ltac:(lia) HR1
              ltac:(unfold I1; lia) ltac:(lia) HY l K (3 * kk + n') (fbehind P1 g r)) as (Zc & RF & QF).
  assert (RC : forall l0 r0, cfgK KE [h] X l0 n' (([S0]^^(bres Iv) ++ fzBL P1 (Nfz P1 + g)) *> r0) -[tm]->*
                             cfgK KE [] Z l0 (3 * kk + n') (([S0]^^(6 * Lp P1 - c) ++ fbL P1 g) *> r0)).
  { intros l0 r0. rewrite !Str_app_assoc, <- fzB_L, <- fbehind_L. apply RL. }
  apply conserve_K in RC. rewrite !length_app, !len_p1, (word_cells P1 g HP) in RC.
  exists Zc. split.
  - eapply evstep_trans; [exact R'|]. eapply evstep_trans; [apply RL|].
    rewrite Nat2N.id in RF. replace (S q - 1) with q in RF by lia. apply progress_evstep. exact RF.
  - rewrite QF. cbn [kT tlen tc length]. unfold I1. cbn [tlen tc length kT] in *. change Sym with sym in *. lia.
Qed.
Theorem small_lifeR q P1 e r1 g : 2 <= q -> q + 1 <= P1 -> bandR q e ->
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
    destruct (wake_refreezeR 1 q Iv w1 (N.of_nat (r1 - u)) P1 g Hq ltac:(lia) HR HB ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; lia) ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; lia)
                ltac:(lia) ltac:(unfold Iv; lia) ltac:(cbv zeta; rewrite EY; unfold gapYn; lia) l K (3 * (Lp q - 2) + 2) r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [1] w1 ltac:(discriminate) eq_refl) in QZ. unfold w1 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 21) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate.
    eapply evstep_trans; [exact (without_counter _ _ _ _ RJ)|exact R].
Qed.
