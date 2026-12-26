From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c3_train lin3d26_hand lin3s_shed.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d14_kappa lin3d18_frame lin3d18_late lin3d18_lock lin3d25_comp.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma late_split P rho : rho < Lp P -> exists Y,
  enc (1 :: 0 :: dg (pA :: blk P rho) ++ [0]) = T1 :: T0 :: T1 :: Y /\
  Tp :: T1 :: Y = enc (phiO P (rho + Lp P + 1)).
Proof.
  intro Hr. exists (T0 :: enc (dg (blk P rho) ++ [0])). split; [reflexivity|].
  unfold phiO. replace (rho + Lp P + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (rho + Lp P + 1 <=? Lp P) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (rho + Lp P + 1 - Lp P - 1) with rho by lia. reflexivity.
Qed.
Lemma dsum_late_final P rho : rho < Lp P ->
  dsum (2 :: 2 :: dg (pA :: blk P rho) ++ [0]) = dsum (phiO P (rho + Lp P + 1)) + 3.
Proof.
  intro Hr. unfold phiO. replace (rho + Lp P + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (rho + Lp P + 1 <=? Lp P) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (rho + Lp P + 1 - Lp P - 1) with rho by lia. cbn [dg pdig app dsum]. lia.
Qed.
Lemma dsum_contact P s : 1 <= s <= P ->
  dsum (2 :: 1 :: dg (blk P (s - 1) ++ [pC]) ++ [0]) = dsum (phiO P s).
Proof.
  intro Hs. pose proof (Lp_ge P). unfold phiO.
  replace (s =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (s <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
  cbn [dsum]. rewrite !dsum_app, dg_app, dsum_app. cbn [dg pdig app dsum]. lia.
Qed.
Theorem late_out_machine P s rho l0 n h r : 1 <= s <= P -> rho < Lp P ->
  iterw s (blk P (s - 1) ++ [pC]) = pA :: blk P rho ->
  exists u c,
    Z.of_nat (u + c) = (Z.of_nat (dsum (phiO P (rho + Lp P))) - Z.of_nat (dsum (phiO P s)) + 3 * Z.of_nat s + 6)%Z /\
    cfgR l0 n (enc (phiO P s)) (tc t1 *> [S0]^^0 *> mk6 *> [S0]^^(u + c + h) *> r) -[tm]->+
    cfgR (lin3s_shed.shed_base l0 (3 + (3 * s + n))) 2 (enc (phiO P (rho + Lp P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros Hs Hr HW.
  assert (EB := blk_late (s - 1) P ltac:(lia)).
  set (z := blk (P - (s - 1) - 1) (Lp (P - (s - 1) - 1) - 1)) in EB.
  set (w := repeat pD (s - 1) ++ pDp :: z).
  destruct (climb (s - 1) (z ++ [pC])) as [H0 (z' & Ei & Hcr)].
  rewrite app_climb in H0, Ei. fold w in H0, Ei.
  destruct (iter_odd_ovf t1 (or_intror eq_refl) (s - 1) (w ++ [pC]) H0 ltac:(rewrite Ei; exact Hcr)) as [u Hu].
  replace (S (s - 1)) with s in Hu by lia.
  assert (Ew : w ++ [pC] = blk P (s - 1) ++ [pC]) by (rewrite EB; reflexivity).
  rewrite Ew, HW in Hu.
  destruct (late_split P rho Hr) as (Y & HY1 & HY2).
  destruct (conjO P (rho + Lp P + 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc].
  replace (rho + Lp P + 1 - 1) with (rho + Lp P) in Hc by lia.
  exists u, c. split.
  - pose proof (iterC_cells _ _ _ _ _ _ Hu) as C1. pose proof (roundT_cells _ _ _ _ _ Hc) as C2.
    rewrite !rl_enc in C1, C2.
    rewrite dsum_late_final, dsum_contact in C1 by lia.
    rewrite !len_phiO in C2.
    assert (L1 : length (2 :: 2 :: dg (pA :: blk P rho) ++ [0]) = length (2 :: 1 :: dg (blk P (s - 1) ++ [pC]) ++ [0])).
    { cbn [length]. rewrite !length_app, !dg_len'. cbn [length]. rewrite ?length_app, !blk_len. cbn [length]. lia. }
    rewrite L1 in C1. lia.
  - replace (enc (phiO P s)) with (enc (2 :: [1] ++ dg (blk P (s - 1)) ++ [0]))
      by (rewrite (phiO_late P s Hs), EB; reflexivity).
    rewrite (lin3c3_train.t1_g0_pair [1] (blk P (s - 1)) l0 n ([S0]^^(u + c + h) *> r)). cbn [app].
    rewrite <- Nat.add_assoc, zeros_add.
    destruct (iterC_steps _ _ _ _ _ _ l0 n 0 ([S0]^^(c + h) *> r) Hu) as [t [_ Ht]].
    rewrite Nat.add_0_r in Ht. cbn [lpow Str_app] in Ht.
    eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Ht)|].
    eapply progress_trans.
    + exact (roundT_sound _ _ _ _ _ l0 (3 * s + n) ([S0]^^(c + h) *> r) (round_22 (dg (pA :: blk P rho) ++ [0]) t1)).
    + rewrite HY1, zeros_add. rewrite <- HY2 in Hc. exact (shedT_sound l0 (3 + (3 * s + n)) Y _ t1 t1 c ([S0]^^h *> r) Hc).
Qed.
Theorem late_out_margin P s rho (e : Z) (H u c h : nat) : 1 <= s <= P -> rho < Lp P ->
  (UO P t1 s + e = 0)%Z -> H = u + c + h ->
  Z.of_nat (u + c) = (Z.of_nat (dsum (phiO P (rho + Lp P))) - Z.of_nat (dsum (phiO P s)) + 3 * Z.of_nat s + 6)%Z ->
  (Z.of_nat h - UO P t1 (rho + Lp P) = Z.of_nat H - 3 * Z.of_nat (rho + Lp P) - 6 + e)%Z.
Proof.
  intros Hs Hr HU HH Huc. pose proof (Lp_ge P).
  rewrite (UO_formula P (rho + Lp P)) by lia. rewrite (UO_formula P s) in HU by lia. subst H. lia.
Qed.
Theorem late_law_iff P (so : nat) (e H : Z) :
  (H - 3 * Z.of_nat so - 6 + e = 4 * e + (H - 2 ^ muZ P) + cA P <->
   3 * (2 * Z.of_nat (Lp P) - 2 - Z.of_nat so) = cA P + 3 * e - 2)%Z.
Proof. pose proof (lin3d26_hand.six_Lp P). lia. Qed.
Theorem late_entry_machine P s0 s rho (e : Z) l0 n H r : 1 <= s <= P -> s0 <= 2 * Lp P -> rho < Lp P ->
  (UO P t1 s + e = 0)%Z -> (UO P t1 (s - 1) = UO P t1 s - 4)%Z -> (0 <= UO P t1 s0 + e)%Z ->
  iterw s (blk P (s - 1) ++ [pC]) = pA :: blk P rho ->
  (0 <= Z.of_nat H - 3 * Z.of_nat (rho + Lp P) - 6 + e + UO P t1 (rho + Lp P))%Z ->
  exists G h, Z.of_nat G = (UO P t1 s0 + e)%Z /\
    (Z.of_nat h - UO P t1 (rho + Lp P) = Z.of_nat H - 3 * Z.of_nat (rho + Lp P) - 6 + e)%Z /\
    cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (lin3s_shed.shed_base l0 (3 + (3 * s0 + n))) 2 (enc (phiO P (rho + Lp P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros Hs Hs0 Hr HU HU1 HG HW Hh. pose proof (Lp_ge P) as HL.
  assert (Hle : s <= s0).
  { destruct (Nat.le_gt_cases s s0) as [|Hgt]; [assumption|].
    pose proof (UO_mono P s0 (s - 1) ltac:(lia) ltac:(lia)). lia. }
  destruct (late_out_machine P s rho l0 (3 * (s0 - s) + n) 0 r Hs Hr HW) as (u & c & Huc & _).
  set (h := Z.to_nat (Z.of_nat H - Z.of_nat (u + c))).
  assert (Hhz : H = u + c + h).
  { pose proof (late_out_margin P s rho e (u + c) u c 0 Hs Hr HU ltac:(lia) Huc) as M.
    unfold h. rewrite (UO_formula P (rho + Lp P)) in Hh, M by lia. lia. }
  destruct (late_out_machine P s rho l0 (3 * (s0 - s) + n) h r Hs Hr HW) as (u' & c' & Huc' & Hrun).
  assert (Euc : u' + c' = u + c) by lia.
  exists (usedF (FO P t1) s0 (s0 - s) + 0), h. split.
  - rewrite Nat.add_0_r, usedF_UO by lia. replace (s0 - (s0 - s)) with s by lia. lia.
  - split.
    + apply (late_out_margin P s rho e H u c h Hs Hr HU Hhz Huc).
    + apply jump_then; [lia | lia |]. rewrite Hhz, <- Euc.
      replace (3 * s + (3 * (s0 - s) + n)) with (3 * s0 + n) in Hrun by lia. exact Hrun.
Qed.
