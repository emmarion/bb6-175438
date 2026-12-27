(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert s_collision_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3d26_hand.
Import lin3t_round lin3k_phi lin3d14_kappa lin3d16_seeds lin3d25_comp.
Local Open Scope Z_scope.
Definition wk (n : nat) : nat := 50 + 80 * Lp n.
Lemma six_Lp P : 6 * Z.of_nat (Lp P) = 2 ^ muZ P - 2.
Proof.
  pose proof (Lp_Z P) as L. rewrite pow4_pow2 in L. unfold muZ.
  replace (Z.of_nat (2 * P + 3)) with (2 * Z.of_nat (S P) + 1) by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma Lp_ge4 p : (4 * p + 1 <= Lp (S p))%nat.
Proof. pose proof (lin3d18_late.Lp_ge p). cbn [Lp]. lia. Qed.
Lemma cA_closed n : cA (pk (S n)) = 414 * Z.of_nat (Lp n) + 122.
Proof.
  pose proof (e_pkn (S n)) as E. cbn [Nat.eqb] in E.
  destruct (pk (S n)) as [|p] eqn:Ep; [unfold pk in Ep; lia|].
  destruct (cA_eq_cB p t1 (or_intror eq_refl)) as [_ E2]. unfold cA. rewrite E in E2.
  unfold pk in Ep. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in E2. lia.
Qed.
End lin3d26_hand.

Module lin3d27_late.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d14_kappa lin3d18_frame lin3d18_late lin3d18_lock
 lin3d25_comp.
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
End lin3d27_late.

Module lin3d27_levels.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d16_seeds lin3d18_frame lin3d18_late lin3d25_comp lin3d26_hand
 lin3d27_late.
Definition LateComp (n : nat) : Prop := exists s, 1 <= s <= pk n /\
  (UO (pk n) t1 s + eBk n = 0)%Z /\ (UO (pk n) t1 (s - 1) = UO (pk n) t1 s - 4)%Z /\
  iterw s (blk (pk n) (s - 1) ++ [pC]) = pA :: blk (pk n) (Lp (pk n) - 2 - wk (n - 1)).
Lemma wk_room n : 1 <= n -> wk (n - 1) + 2 <= Lp (pk n).
Proof.
  intro H. destruct n as [|n]; [lia|]. replace (S n - 1) with n by lia.
  unfold pk, wk. pose proof (Lp_ge4 (46 * Lp n + 12)) as L.
  replace (46 * Lp n + 13) with (S (46 * Lp n + 12)) by lia. pose proof (Lp_pos n). lia.
Qed.
Lemma wk_law n : 1 <= n -> (3 * Z.of_nat (wk (n - 1)) = cA (pk n) + 3 * eBk n - 2)%Z.
Proof.
  intro H. destruct n as [|n]; [lia|]. replace (S n - 1) with n by lia.
  rewrite cA_closed. destruct (level_closed n) as (_ & _ & _ & _ & HB & _). rewrite HB.
  unfold wk. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. lia.
Qed.
Theorem late_entry_level n : 1 <= n -> LateComp n ->
  forall s0 l0 nf H r, s0 <= 2 * Lp (pk n) -> (0 <= UO (pk n) t1 s0 + eBk n)%Z ->
  (Z.of_nat H = 2 ^ muZ (pk n) - 3 * z0k n - cA (pk n))%Z ->
  exists G h, Z.of_nat G = (UO (pk n) t1 s0 + eBk n)%Z /\
    (Z.of_nat h - UO (pk n) t1 (2 * Lp (pk n) - 2 - wk (n - 1)) = z1k n)%Z /\
    cfgR l0 nf (enc (phiO (pk n) s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (lin3s_shed.shed_base l0 (3 + (3 * s0 + nf))) 2 (enc (phiO (pk n) (2 * Lp (pk n) - 2 - wk (n - 1))))
         (tc t1 *> [S0]^^h *> r).
Proof.
  intros Hn (s & Hs & HU & HU1 & HW) s0 l0 nf H r Hs0 HG HH.
  set (P := pk n) in *. pose proof (wk_room n Hn) as HR. fold P in HR.
  set (rho := Lp P - 2 - wk (n - 1)) in *.
  assert (Erho : rho + Lp P = 2 * Lp P - 2 - wk (n - 1)) by (unfold rho; lia).
  assert (Hlaw : (Z.of_nat H - 3 * Z.of_nat (rho + Lp P) - 6 + eBk n = z1k n)%Z).
  { pose proof (wk_law n Hn) as W. fold P in W.
    pose proof (proj2 (late_law_iff P (rho + Lp P) (eBk n) (Z.of_nat H))) as L.
    rewrite L by (rewrite Erho; rewrite Nat2Z.inj_sub by (clear - Erho HR P W rho;lia); rewrite Nat2Z.inj_sub by (clear - Erho HR P W rho;lia); (clear - Erho HR P W rho;lia)).
    rewrite HH. unfold z1k. fold P. lia. }
  assert (Hz1 : (0 < z1k n)%Z).
  { destruct n as [|n']; [clear - Hn; lia|]. destruct (level_closed n') as (_ & _ & _ & _ & _ & _ & H1 & _).
    rewrite H1. pose proof (Lp_pos n'). lia. }
  assert (HUn : (0 <= UO P t1 (rho + Lp P))%Z) by (apply UO_nonneg; [right; reflexivity | (clear - Erho HR P rho;lia)]).
  destruct (late_entry_machine P s0 s rho (eBk n) l0 nf H r Hs Hs0 ltac:(unfold rho; (clear - Erho HR P rho;lia)) HU HU1 HG HW ltac:(clear - Erho HR HUn Hlaw Hz1 P rho;lia))
    as (G & h & HG' & Hh & Hrun).
  exists G, h. rewrite <- Erho. split; [exact HG'|]. split; [(clear - Erho HR Hh Hlaw P rho;lia) | exact Hrun].
Qed.
Lemma UO_calc P s : s <= 2 * Lp P ->
  UO P t1 s = (3 * Z.of_nat s + Z.of_nat (dsum (phiON P 0)) - Z.of_nat (dsum (phiON P (N.of_nat s))))%Z.
Proof.
  intro Hs. rewrite UO_formula by exact Hs. rewrite lin3d23_casc.phiON_eq.
  change 0%N with (N.of_nat 0). rewrite lin3d23_casc.phiON_eq. reflexivity.
Qed.
Lemma blk_rho_N n : 1 <= n ->
  blk (pk n) (Lp (pk n) - 2 - wk (n - 1)) = blkFast (pk n) (LpN (pk n) - 2 - N.of_nat (wk (n - 1)))%N.
Proof.
  intro Hn. pose proof (wk_room n Hn). rewrite blkFast_eq, <- blkN_eq. f_equal. rewrite LpN_eq. lia.
Qed.
Lemma blk_small P k : blk P k = blkFast P (N.of_nat k).
Proof. rewrite blkFast_eq, blkN_eq. reflexivity. Qed.
Lemma le2Lp P s : s <= P -> s <= 2 * Lp P.
Proof. intro H. pose proof (Lp_ge P). lia. Qed.
Ltac late_level n s :=
  exists s;
  assert (Hsp : s <= pk n) by (cbn [pk Lp]; lia);
  split; [lia|];
  pose proof (le2Lp (pk n) s Hsp) as Hs2;
  pose proof (le2Lp (pk n) (s - 1) (Nat.le_trans _ _ _ (Nat.le_sub_l s 1) Hsp)) as Hs1;
  split; [rewrite (UO_calc _ _ Hs2); destruct (level_closed (n - 1)) as (_ & _ & _ & _ & HB & _);
          change (S (n - 1)) with n in HB; rewrite HB; vm_compute; reflexivity|];
  split; [rewrite (UO_calc _ _ Hs2), (UO_calc _ _ Hs1); vm_compute; reflexivity|];
  rewrite (blk_rho_N n ltac:(lia)), blk_small; vm_compute; reflexivity.
Theorem LateComp_1 : LateComp 1.
Proof. late_level 1%nat 17%nat. Qed.
End lin3d27_levels.

Module lin3d36_late.
Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d16_epk lin3d16_seeds lin3d18_frame lin3d18_late lin3d26_hand lin3d27_levels.
Lemma rndc_app u : ~ In pBp u -> forall cin y,
  rndc cin (u ++ y) = let '(y', c, e) := rndc cin y in let '(u', c', _) := rndc c u in (u' ++ y', c', e).
Proof.
  induction u as [|x u IH]; intros Hb cin y.
  - cbn [app]. destruct (rndc cin y) as [[y' c] e]. reflexivity.
  - assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    assert (Hu : ~ In pBp u) by (intro; apply Hb; right; assumption).
    specialize (IH Hu cin y). cbn [app].
    destruct x; try congruence; cbn [rndc]; rewrite IH;
      destruct (rndc cin y) as [[y' c] e]; destruct (rndc c u) as [[u' c'] e']; reflexivity.
Qed.
Lemma r1_app u y : ~ In pBp u -> r1 (u ++ y) = fst (fst (rndc (cr y) u)) ++ r1 y.
Proof.
  intro Hb. unfold r1, cr, rnd. rewrite (rndc_app u Hb). destruct (rndc true y) as [[y' c] e].
  cbn [fst snd]. destruct (rndc c u) as [[u' c'] e']. reflexivity.
Qed.
Lemma rndc_repA k : rndc false (repeat pA k) = (repeat pA k, false, true).
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat rndc]. rewrite IH. reflexivity. Qed.
Lemma rndc_repC k : rndc false (repeat pC k) = (repeat pC k, false, true).
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat rndc]. rewrite IH. reflexivity. Qed.
Lemma rndc_top j k : rndc false (repeat pD (S j) ++ pDp :: repeat pA k) =
  (repeat pD j ++ pDp :: repeat pA (S k), false, true).
Proof.
  induction j as [|j IH].
  - cbn [repeat app rndc]. rewrite rndc_repA. reflexivity.
  - change (repeat pD (S (S j)) ++ pDp :: repeat pA k) with (pD :: (repeat pD (S j) ++ pDp :: repeat pA k)).
    cbn [rndc]. rewrite IH. reflexivity.
Qed.
Lemma noB_top j k : ~ In pBp (repeat pD j ++ pDp :: repeat pA k).
Proof.
  intro H. apply in_app_or in H. destruct H as [H|[H|H]]; [| discriminate |];
    apply repeat_spec in H; discriminate.
Qed.
Lemma top_step j k y : cr y = false ->
  r1 (repeat pD (S j) ++ pDp :: repeat pA k ++ y) = repeat pD j ++ pDp :: repeat pA (S k) ++ r1 y.
Proof.
  intro Hc. replace (repeat pD (S j) ++ pDp :: repeat pA k ++ y) with ((repeat pD (S j) ++ pDp :: repeat pA k) ++ y)
    by (rewrite <- app_assoc; reflexivity).
  rewrite r1_app by apply (noB_top (S j) k). rewrite Hc, rndc_top. cbn [fst]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma top_last k y : cr y = false -> r1 (pDp :: repeat pA k ++ y) = repeat pA (S k) ++ r1 y.
Proof.
  intro Hc. change (pDp :: repeat pA k ++ y) with ((pDp :: repeat pA k) ++ y).
  rewrite r1_app by apply (noB_top 0 k). rewrite Hc. cbn [rndc]. rewrite rndc_repA. reflexivity.
Qed.
Lemma top_iter_gen j k y : forall t, t <= j -> (forall t', t' < t -> cr (iterw t' y) = false) ->
  iterw t (repeat pD j ++ pDp :: repeat pA k ++ y) = repeat pD (j - t) ++ pDp :: repeat pA (t + k) ++ iterw t y.
Proof.
  induction t as [|t IH]; intros Ht Hc.
  - cbn [iterw]. replace (j - 0) with j by lia. reflexivity.
  - cbn [iterw]. rewrite IH by (try lia; intros; apply Hc; lia).
    replace (j - t) with (S (j - S t)) by lia. rewrite top_step by (apply Hc; lia). reflexivity.
Qed.
Theorem top_iter j k y : (forall t, t <= j -> cr (iterw t y) = false) ->
  iterw (S j) (repeat pD j ++ pDp :: repeat pA k ++ y) = repeat pA (S (j + k)) ++ iterw (S j) y.
Proof.
  intro Hc. cbn [iterw]. rewrite (top_iter_gen j k y j (le_n _)) by (intros; apply Hc; lia).
  replace (j - j) with 0 by lia. cbn [repeat app]. rewrite top_last by (apply Hc; lia). reflexivity.
Qed.
Lemma r1_blk p rho : 1 <= rho < Lp p -> r1 (blk p rho) = blk p (rho - 1) /\ cr (blk p rho) = false.
Proof.
  intro H. destruct (rnd_blk p rho ltac:(lia)) as [e He]. unfold r1, cr. rewrite He. cbn [fst snd].
  unfold predw. replace (rho =? 0) with false by (symmetry; apply Nat.eqb_neq; lia). split; reflexivity.
Qed.
Lemma iterw_blk p rho : forall t, t <= rho -> rho < Lp p -> iterw t (blk p rho) = blk p (rho - t).
Proof.
  induction t as [|t IH]; intros Ht Hr; [cbn; f_equal; lia|].
  cbn [iterw]. rewrite IH by lia. rewrite (proj1 (r1_blk p (rho - t) ltac:(lia))). f_equal. lia.
Qed.
Lemma Lp2 k : Lp (k + 2) = 16 * Lp k + 5.
Proof. replace (k + 2) with (S (S k)) by lia. cbn [Lp]. lia. Qed.
Lemma Lp4 k : Lp (k + 4) = 256 * Lp k + 85.
Proof. replace (k + 4) with (S (S (S (S k)))) by lia. cbn [Lp]. lia. Qed.
Lemma Lp5 k : Lp (k + 5) = 1024 * Lp k + 341.
Proof. replace (k + 5) with (S (S (S (S (S k))))) by lia. cbn [Lp]. lia. Qed.
Lemma crun_X k : forall x, 3 * x + 13 = 16 * Lp k + 2 * k ->
  blk (k + 2) x = repeat pC k ++ [pD; pDp] /\ blk (k + 2) (x - 1) = repeat pC k ++ [pDp; pB].
Proof.
  induction k as [|k IH]; intros x Hx.
  - cbn [Lp] in Hx. assert (x = 1) by lia. subst x. split; reflexivity.
  - pose proof (Lp_ge k) as G. pose proof (Lp_pos k).
    replace (S k + 2) with (S (k + 2)) by lia. cbn [Lp] in Hx. pose proof (Lp2 k) as L2.
    rewrite (blkS_C (k + 2) x) by lia. rewrite (blkS_C (k + 2) (x - 1)) by lia.
    destruct (IH (x - Lp (k + 2) - 1) ltac:(lia)) as [E1 E2].
    replace (x - 1 - Lp (k + 2) - 1) with (x - Lp (k + 2) - 1 - 1) by lia.
    rewrite E1, E2. split; reflexivity.
Qed.
Lemma crun_Y k : forall y, 3 * y + 7 = 256 * Lp k + 2 * k -> blk (k + 4) y = repeat pC k ++ [pD; pA; pA; pDp].
Proof.
  induction k as [|k IH]; intros y Hy.
  - cbn [Lp] in Hy. assert (y = 83) by lia. subst y. reflexivity.
  - pose proof (Lp_ge k) as G. pose proof (Lp_pos k).
    replace (S k + 4) with (S (k + 4)) by lia. cbn [Lp] in Hy. pose proof (Lp4 k) as L4.
    rewrite (blkS_C (k + 4) y) by lia. rewrite (IH (y - Lp (k + 4) - 1)) by lia. reflexivity.
Qed.
Lemma Lp_mod3 n : exists q, Lp n + 2 * n + 2 = 3 * q.
Proof.
  induction n as [|n [q IH]]; [exists 1; reflexivity|].
  exists (4 * q - 2 * n - 1). cbn [Lp]. lia.
Qed.
Section Level.
Variable n0 : nat.
Let b := Lp n0.
Let P := 184 * b + 59.
Variable s : nat.
Hypothesis Hs3 : 3 * s = 232 * b - n0 + 50.
Let i := P - s - n0 - 4.
Lemma b_ge : 4 * n0 + 1 <= b.
Proof. apply lin3d16_epk.Lp_ge4. Qed.
Lemma s_range : 2 <= s /\ s + n0 + 4 <= P /\ 3 * i = 320 * b + 115 - 2 * n0.
Proof. pose proof b_ge. unfold i, P. (clear - H Hs3 P b; lia). Qed.
Lemma P_eq : pk (S (S n0)) = P.
Proof. unfold P, b. cbn [pk Lp]. lia. Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3b1_jump.LpN.
Lemma blk_T : blk (n0 + 4) (Lp (n0 + 4) - (1 + i)) = pB :: repeat pC (S n0) ++ [pD; pDp] /\
              blk (n0 + 4) (Lp (n0 + 4) - (1 + (i + 1))) = pB :: repeat pC (S n0) ++ [pDp; pB].
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof b_ge.
  rewrite Lp4. fold b. replace (n0 + 4) with (S (n0 + 3)) by lia. pose proof (Lp3 n0) as L3. fold b in L3.
  set (R := 256 * b + 85 - (1 + i)).
  assert (HR : 3 * R = 448 * b + 137 + 2 * n0) by (unfold R; lia).
  rewrite (blkS_B (n0 + 3) R) by lia.
  rewrite (blkS_B (n0 + 3) (256 * b + 85 - (1 + (i + 1)))) by (unfold R in HR; (clear - H Hs3 L3 P b i; lia)).
  assert (HX : 3 * (R - 2 * Lp (n0 + 3) - 2) + 13 = 16 * Lp (S n0) + 2 * S n0)
    by (rewrite L3; cbn [Lp]; fold b; (clear - H Hs3 P R b i; lia)).
  destruct (crun_X (S n0) _ HX) as [E1 E2]. replace (S n0 + 2) with (n0 + 3) in E1, E2 by (clear;lia).
  rewrite E1. pattern (256 * b + 85 - (1 + (i + 1)) - 2 * Lp (n0 + 3) - 2).
  match goal with |- ?P ?t => refine (@eq_ind_r _ (R - 2 * Lp (n0 + 3) - 2 - 1) P _ t _); [cbv beta | unfold R; clear; lia] end.
  rewrite E2. split; reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3b1_jump.LpN.
Theorem blk_P_s1 : blk P (s - 1) = repeat pD (s - 1) ++ pDp :: repeat pA i ++ pB :: repeat pC (S n0) ++ [pD; pDp].
Proof.
  pose proof s_range as (H1 & H2 & H3).
  rewrite (blk_late (s - 1) P) by lia. f_equal. f_equal.
  replace (P - (s - 1) - 1) with (i + (n0 + 4)) by (unfold i; lia).
  rewrite (arun i (n0 + 4) 1) by (try rewrite Lp4; fold b; lia).
  rewrite (proj1 blk_T). reflexivity.
Qed.
Theorem blk_P_s2 : blk P (s - 2) = repeat pD (s - 2) ++ pDp :: repeat pA (i + 1) ++ pB :: repeat pC (S n0) ++ [pDp; pB].
Proof.
  pose proof s_range as (H1 & H2 & H3).
  rewrite (blk_late (s - 2) P) by lia. f_equal. f_equal.
  replace (P - (s - 2) - 1) with ((i + 1) + (n0 + 4)) by (unfold i; (clear - H2 Hs3 P b; lia)).
  rewrite (arun (i + 1) (n0 + 4) 1) by (try rewrite Lp4; fold b; lia).
  replace (1 + (i + 1)) with (1 + (i + 1)) by reflexivity.
  rewrite (proj2 blk_T). reflexivity.
Qed.
Let y := pB :: repeat pC (S n0) ++ [pD; pDp; pC].
Let Y := (256 * b + 2 * n0 - 7) / 3.
Lemma Y_eq : 3 * Y + 7 = 256 * b + 2 * n0.
Proof.
  destruct (Lp_mod3 n0) as [q Hq]. fold b in Hq. pose proof b_ge.
  assert (E : 256 * b + 2 * n0 - 7 = (256 * q - 170 * n0 - 173) * 3) by (clear - H Hq Hs3 P b; lia).
  unfold Y. rewrite E, Nat.div_mul by lia. (clear - E H Hq Hs3 P b; lia).
Qed.
Let R2 := Y + 2 * Lp (n0 + 4) + 2.
Lemma noB_BC : ~ In pBp (pB :: repeat pC n0).
Proof. intros [H|H]; [discriminate|]. apply repeat_spec in H. discriminate. Qed.
Lemma y_split : y = (pB :: repeat pC n0) ++ [pC; pD; pDp; pC].
Proof.
  unfold y. replace (S n0) with (n0 + 1) by lia. rewrite repeat_app.
  rewrite <- app_assoc. reflexivity.
Qed.
Lemma y_round1 : r1 y = (pB :: repeat pC n0) ++ [pC; pDp; pA; pD] /\ cr y = false.
Proof.
  rewrite y_split. split.
  - rewrite r1_app by apply noB_BC. cbn [rndc r1 cr rnd fst snd app]. rewrite rndc_repC. reflexivity.
  - unfold cr, rnd. rewrite (rndc_app _ noB_BC). cbn [rndc r1 cr rnd fst snd app]. rewrite rndc_repC. reflexivity.
Qed.
Lemma y_round2 : r1 (r1 y) = (pB :: repeat pC n0) ++ [pD; pA; pA; pDp] /\ cr (r1 y) = false.
Proof.
  rewrite (proj1 y_round1). split.
  - rewrite r1_app by apply noB_BC. cbn [rndc r1 cr rnd fst snd app]. rewrite rndc_repC. reflexivity.
  - unfold cr, rnd. rewrite (rndc_app _ noB_BC). cbn [rndc r1 cr rnd fst snd app]. rewrite rndc_repC. reflexivity.
Qed.
Lemma y2_canon : (pB :: repeat pC n0) ++ [pD; pA; pA; pDp] = blk (n0 + 5) R2 /\ R2 < Lp (n0 + 5).
Proof.
  pose proof Y_eq. pose proof b_ge. pose proof (Lp4 n0) as L4. pose proof (Lp5 n0) as L5. fold b in L4, L5.
  split; [| unfold R2; lia].
  replace (n0 + 5) with (S (n0 + 4)) by lia.
  rewrite (blkS_B (n0 + 4) R2) by (unfold R2; lia).
  replace (R2 - 2 * Lp (n0 + 4) - 2) with Y by (unfold R2; (clear - H H0 Hs3 L4 P R2 Y b;lia)).
  rewrite (crun_Y n0 Y) by (fold b; lia). reflexivity.
Qed.
Lemma y_iter t : 2 <= t -> t - 2 <= R2 -> iterw t y = blk (n0 + 5) (R2 - (t - 2)).
Proof.
  intros H1 H2. replace t with ((t - 2) + 2) by lia. rewrite iterw_add.
  change (iterw 2 y) with (r1 (r1 y)). rewrite (proj1 y_round2), (proj1 y2_canon).
  replace (t - 2 + 2 - 2) with (t - 2) by lia. apply iterw_blk; [lia | apply y2_canon].
Qed.
Lemma y_nocarry t : t <= s - 1 -> cr (iterw t y) = false.
Proof.
  intro Ht. pose proof Y_eq. pose proof b_ge. pose proof (Lp4 n0) as L4. fold b in L4.
  destruct t as [|[|t]].
  - exact (proj2 y_round1).
  - exact (proj2 y_round2).
  - rewrite y_iter by (unfold R2; (clear - H H0 Hs3 Ht L4 P Y b;lia)). refine (proj2 (r1_blk (n0 + 5) _ _)).
    pose proof (proj2 y2_canon). unfold R2 in *. (clear - H H0 H1 Hs3 Ht L4 P R2 Y b; lia).
Qed.
Let J := 320 * b + 132.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3b1_jump.LpN.
Theorem late_word : iterw s (blk P (s - 1) ++ [pC]) = pA :: blk P (Lp P - J).
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof Y_eq. pose proof b_ge.
  pose proof (Lp4 n0) as L4. pose proof (Lp5 n0) as L5. fold b in L4, L5.
  rewrite blk_P_s1.
  replace ((repeat pD (s - 1) ++ pDp :: repeat pA i ++ pB :: repeat pC (S n0) ++ [pD; pDp]) ++ [pC])
    with (repeat pD (s - 1) ++ pDp :: repeat pA i ++ y)
    by (unfold y; rewrite <- !app_assoc; cbn [app]; f_equal; f_equal; rewrite <- !app_assoc; cbn [app];
        f_equal; f_equal; rewrite <- !app_assoc; reflexivity).
  replace s with (S (s - 1)) at 1 by lia.
  rewrite top_iter by (intros; apply y_nocarry; lia).
  replace (S (s - 1)) with s by lia.
  rewrite y_iter by (unfold R2; lia).
  set (kA := 184 * b + 54 - n0).
  replace (S (s - 1 + i)) with (S kA) by (unfold kA, i, P; (clear - H2 Hs3 P b; lia)). cbn [repeat app]. f_equal.
  replace P with (kA + (n0 + 5)) by (unfold kA, P; (clear - H H0 H2 H3 Hs3 L4 P R2 Y b i kA; lia)).
  rewrite (arun kA (n0 + 5) J) by (unfold J, kA; (first [clear - L5 P b; lia | clear - P b; lia | lia])).
  replace (R2 - (s - 2)) with (Lp (n0 + 5) - (J + kA)) by (unfold J, kA, R2; (clear - H H2 Hs3 L4 L5 P Y b; lia)). reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3b1_jump.LpN.
Lemma dsum_dg_repC k : dsum (dg (repeat pC k)) = 0.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. exact IH. Qed.
Lemma dsum_shape a c k u :
  dsum (dg (repeat pD a ++ pDp :: repeat pA c ++ pB :: repeat pC k ++ u)) = a + 2 + c + 2 + dsum (dg u).
Proof.
  rewrite dsum_dg_app, dsum_dg_repD. cbn [dg pdig app]. cbn [dsum]. rewrite dsum_dg_repA.
  cbn [dg pdig app]. cbn [dsum]. rewrite dsum_dg_app, dsum_dg_repC. lia.
Qed.
Lemma dsum_phiO_s Q t : 1 <= t <= Lp Q -> dsum (phiO Q t) = 3 + dsum (dg (blk Q (t - 1))).
Proof.
  intro Ht. unfold phiO. replace (t =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (t <=? Lp Q) with true by (symmetry; apply Nat.leb_le; lia).
  cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia.
Qed.
Lemma dsum_s1 : dsum (phiO P s) = s + i + 9.
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof (Lp_ge P).
  rewrite dsum_phiO_s by lia. rewrite blk_P_s1, dsum_shape. cbn. (clear - Hs3 P b; lia).
Qed.
Lemma dsum_s2 : dsum (phiO P (s - 1)) = s + i + 10.
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof (Lp_ge P).
  rewrite dsum_phiO_s by lia. replace (s - 1 - 1) with (s - 2) by (clear - H1 H2 H3 Hs3 P b i; lia).
  rewrite blk_P_s2, dsum_shape. cbn. (clear - Hs3 P b; lia).
Qed.
Lemma SW_P : SW P = P - 1.
Proof.
  unfold P, b. pose proof (SW_pk (S n0) ltac:(lia)) as E. cbn [Lp] in E.
  replace (184 * Lp n0 + 59) with (46 * (4 * Lp n0 + 1) + 13) by lia. rewrite E. lia.
Qed.
Theorem UO_s : (UO P t1 s = 232 * Z.of_nat b + 48)%Z.
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof (Lp_ge P).
  rewrite UO_formula by lia. rewrite dsum_s1, dsum_phiO0, SW_P. unfold i, P in *. clear - H1 H2 H3 Hs3 b i;lia.
Qed.
Theorem UO_s1 : (UO P t1 (s - 1) = UO P t1 s - 4)%Z.
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof (Lp_ge P).
  rewrite !UO_formula by lia. rewrite dsum_s1, dsum_s2. lia.
Qed.
End Level.
Theorem LateComp_ge2 n0 : LateComp (S (S n0)).
Proof.
  destruct (Lp_mod3 n0) as [q Hq]. pose proof (lin3d16_epk.Lp_ge4 n0) as G.
  set (s := 232 * q - 155 * n0 - 138).
  assert (Hs3 : 3 * s = 232 * Lp n0 - n0 + 50) by (unfold s; lia).
  pose proof (s_range n0 s Hs3) as (H1 & H2 & _).
  exists s. rewrite (P_eq n0 s Hs3). split; [lia|]. split.
  - rewrite (UO_s n0 s Hs3). destruct (level_closed (S n0)) as (_ & _ & _ & _ & HB & _). rewrite HB.
    change (Lp (S n0)) with (4 * Lp n0 + 1). lia.
  - split; [exact (UO_s1 n0 s Hs3)|].
    rewrite (late_word n0 s Hs3). f_equal. f_equal.
    replace (S (S n0) - 1) with (S n0) by lia. unfold wk. change (Lp (S n0)) with (4 * Lp n0 + 1). lia.
Qed.
Theorem LateComp_all n : 1 <= n -> LateComp n.
Proof.
  intro H. destruct n as [|[|n0]]; [lia | exact LateComp_1 | exact (LateComp_ge2 n0)].
Qed.
End lin3d36_late.

Module lin3e65_const.
Import lin3k_phi lin3d16_comp lin3d16_seeds lin3d18_comp lin3d18_lock lin3d25_comp lin3d26_hand lin3d27_levels.
Local Open Scope Z_scope.
Definition aL (m : nat) : Z := Z.of_nat (Lp m).
Definition gBk (m : nat) : Z := 834 + 1382 * aL m.
Definition zAk (m : nat) : Z := -266 - 538 * aL m.
Lemma aL_S m : aL (S m) = 4 * aL m + 1.
Proof. unfold aL. cbn [Lp]. lia. Qed.
Lemma Vreg_lin P n s : (s <= 2 * Lp P)%nat -> Vreg P n s = Z.of_nat n + 3 * Z.of_nat s + 7 - Sc P.
Proof.
  intro Hs. rewrite <- (Vreg_jump P n s 0 ltac:(lia) Hs). unfold Vreg, Sc.
  rewrite (UO_calc P 0 ltac:(lia)). change (N.of_nat 0) with 0%N. lia.
Qed.
Theorem gSB_locked m : 2 ^ muZ (pk (S m)) + 1200 * aL m + 676 = 2 ^ muZ (pk (S m)) - cA (pk (S m)) - 3 * zAk m.
Proof. rewrite cA_closed. unfold zAk, aL. lia. Qed.
End lin3e65_const.
