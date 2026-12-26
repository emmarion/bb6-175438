From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d16_epk lin3d16_seeds lin3d18_frame lin3d18_late lin3d26_hand lin3d27_levels.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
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
Proof. pose proof b_ge. unfold i, P. lia. Qed.
Lemma P_eq : pk (S (S n0)) = P.
Proof. unfold P, b. cbn [pk Lp]. lia. Qed.
Lemma blk_T : blk (n0 + 4) (Lp (n0 + 4) - (1 + i)) = pB :: repeat pC (S n0) ++ [pD; pDp] /\
              blk (n0 + 4) (Lp (n0 + 4) - (1 + (i + 1))) = pB :: repeat pC (S n0) ++ [pDp; pB].
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof b_ge.
  rewrite Lp4. fold b. replace (n0 + 4) with (S (n0 + 3)) by lia. pose proof (Lp3 n0) as L3. fold b in L3.
  set (R := 256 * b + 85 - (1 + i)).
  assert (HR : 3 * R = 448 * b + 137 + 2 * n0) by (unfold R; lia).
  rewrite (blkS_B (n0 + 3) R) by lia.
  rewrite (blkS_B (n0 + 3) (256 * b + 85 - (1 + (i + 1)))) by (unfold R in HR; lia).
  assert (HX : 3 * (R - 2 * Lp (n0 + 3) - 2) + 13 = 16 * Lp (S n0) + 2 * S n0)
    by (rewrite L3; cbn [Lp]; fold b; lia).
  destruct (crun_X (S n0) _ HX) as [E1 E2]. replace (S n0 + 2) with (n0 + 3) in E1, E2 by lia.
  rewrite E1. replace (256 * b + 85 - (1 + (i + 1)) - 2 * Lp (n0 + 3) - 2) with (R - 2 * Lp (n0 + 3) - 2 - 1)
    by (unfold R; lia).
  rewrite E2. split; reflexivity.
Qed.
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
  replace (P - (s - 2) - 1) with ((i + 1) + (n0 + 4)) by (unfold i; lia).
  rewrite (arun (i + 1) (n0 + 4) 1) by (try rewrite Lp4; fold b; lia).
  replace (1 + (i + 1)) with (1 + (i + 1)) by reflexivity.
  rewrite (proj2 blk_T). reflexivity.
Qed.
Let y := pB :: repeat pC (S n0) ++ [pD; pDp; pC].
Let Y := (256 * b + 2 * n0 - 7) / 3.
Lemma Y_eq : 3 * Y + 7 = 256 * b + 2 * n0.
Proof.
  destruct (Lp_mod3 n0) as [q Hq]. fold b in Hq. pose proof b_ge.
  assert (E : 256 * b + 2 * n0 - 7 = (256 * q - 170 * n0 - 173) * 3) by lia.
  unfold Y. rewrite E, Nat.div_mul by lia. lia.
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
  replace (R2 - 2 * Lp (n0 + 4) - 2) with Y by (unfold R2; lia).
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
  - rewrite y_iter by (unfold R2; lia). refine (proj2 (r1_blk (n0 + 5) _ _)).
    pose proof (proj2 y2_canon). unfold R2 in *. lia.
Qed.
Let J := 320 * b + 132.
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
  replace (S (s - 1 + i)) with (S kA) by (unfold kA, i, P; lia). cbn [repeat app]. f_equal.
  replace P with (kA + (n0 + 5)) by (unfold kA, P; lia).
  rewrite (arun kA (n0 + 5) J) by (unfold J, kA; lia).
  replace (R2 - (s - 2)) with (Lp (n0 + 5) - (J + kA)) by (unfold J, kA, R2; lia). reflexivity.
Qed.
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
  rewrite dsum_phiO_s by lia. rewrite blk_P_s1, dsum_shape. cbn. lia.
Qed.
Lemma dsum_s2 : dsum (phiO P (s - 1)) = s + i + 10.
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof (Lp_ge P).
  rewrite dsum_phiO_s by lia. replace (s - 1 - 1) with (s - 2) by lia.
  rewrite blk_P_s2, dsum_shape. cbn. lia.
Qed.
Lemma SW_P : SW P = P - 1.
Proof.
  unfold P, b. pose proof (SW_pk (S n0) ltac:(lia)) as E. cbn [Lp] in E.
  replace (184 * Lp n0 + 59) with (46 * (4 * Lp n0 + 1) + 13) by lia. rewrite E. lia.
Qed.
Theorem UO_s : (UO P t1 s = 232 * Z.of_nat b + 48)%Z.
Proof.
  pose proof s_range as (H1 & H2 & H3). pose proof (Lp_ge P).
  rewrite UO_formula by lia. rewrite dsum_s1, dsum_phiO0, SW_P. unfold i, P in *. lia.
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
