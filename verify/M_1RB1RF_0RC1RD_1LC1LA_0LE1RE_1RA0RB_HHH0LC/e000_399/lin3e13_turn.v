From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d0_closure lin3d38_level0 lin3s3_ret lin3s3_walk lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3m2_ahalf lin3m1_ucert lin3e9_inv lin3e9_ret.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition chD (W : list ps) : list nat := 1 :: dg W ++ [0].
Definition chK (W : list ps) : list nat := stk (chD W).
Definition chX (W : list ps) : list rt := enc (2 :: dg W ++ [0]).
Definition resL (l : side) (n : nat) (W : list ps) : side := ls (base l n) (chK W).
Lemma chK_ge2 W : Forall (le 2) (chK W).
Proof.
  unfold chK, stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
  destruct Hx as (y & <- & _). lia.
Qed.
Lemma startsPO'_nz W : lin3w_wipe.startsPO' W = true -> nz W = true.
Proof. destruct W as [|[] W]; cbn; congruence. Qed.
Lemma fw_chunk W V : lin3w_wipe.startsPO' V = true -> lin3w_episodes.fw (chK W) V = chX W ++ tl0 V.
Proof.
  intro HV. apply lin3d0_closure.fw_walk. unfold chK, chX.
  rewrite walk_stk by (try discriminate; apply startsPO'_nz; exact HV). reflexivity.
Qed.
Theorem chunk_walk l n W Ktop W0 r : Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  lin3w_wipe.CHr (resL l n W) Ktop W0 r -[tm]->* cfgR l n (chX W) (rs (tl0 (lin3w_episodes.fw Ktop W0)) r).
Proof.
  intros HK HW.
  assert (E : lin3w_wipe.CHr (resL l n W) Ktop W0 r = lin3w_wipe.CHr (base l n) (Ktop ++ chK W) W0 r).
  { unfold lin3w_wipe.CHr, resL. rewrite lin3s3_ret.ls_app3. reflexivity. }
  rewrite E.
  eapply evstep_trans; [apply lin3w_wipe.walk2_sound; exact HW|].
  rewrite lin3s3_walk.walk2_all by (apply Forall_app; split; [exact HK | apply chK_ge2]).
  cbn [fst snd]. rewrite lin3d0_closure.fw_app, fw_chunk by (apply lin3d38_level0.startsPO'_fw; exact HW).
  unfold cfgR, CHr, lin3w_wipe.CHr. rewrite rs_app. apply evstep_refl.
Qed.
Theorem chunk_round Pb W rho l n r : rnd W = (blk Pb rho, false, true) ->
  cfgR l n (chX W) ([S0]^^4 *> r) -[tm]->+ cfgR l (3 + n) (enc (phiE Pb rho)) r.
Proof.
  intro HR.
  pose proof (bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as HB. rewrite HR in HB.
  cbn [app addLast] in HB.
  exact (roundT_sound _ _ _ _ _ l n r HB).
Qed.
Lemma rs_tl0_rep m R : rs (tl0 (repeat Tp (S m))) R = [S0]^^m *> R.
Proof. cbn [repeat tl0]. rewrite <- (app_nil_r (repeat Tp m)), rs_repP. reflexivity. Qed.
Theorem e13_turnE Pb Wa rhoa na Wb rhob nb l Ktop W0 r0 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> rhoa < Lp Pb ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + g)) *> Z ->
  lin3w_wipe.CHr (resL (resL l nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR l (3 + nb) (enc (phiE Pb rhob)) ([S0]^^(3 * rhoa + na + 2) *> WOv Pb *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr HZ.
  eapply evstep_progress_trans; [apply chunk_walk; assumption|].
  rewrite HZ, zeros_split.
  eapply progress_trans; [exact (chunk_round Pb Wa rhoa _ na _ Ha)|].
  pose proof (bc_ovf_x Pb rhoa (base l nb) (chK Wb) (3 + na) g Z Hr) as R3. cbn [tc Str_app] in R3.
  change (ls (base l nb) (chK Wb)) with (resL l nb Wb) in R3.
  eapply progress_trans; [exact R3|].
  pose proof (chunk_walk l nb Wb [] (repeat Tp (S (3 + (3 * rhoa + (3 + na))))) (WOv Pb *> [S0]^^g *> Z)
                (Forall_nil _) eq_refl) as R4.
  change (lin3w_episodes.fw [] ?x) with x in R4. rewrite rs_tl0_rep in R4.
  eapply evstep_progress_trans; [exact R4|].
  replace (3 + (3 * rhoa + (3 + na))) with (4 + (3 * rhoa + na + 2)) by lia. rewrite zeros_split.
  exact (chunk_round Pb Wb rhob l nb _ Hb).
Qed.
Lemma WOv_D7 Pb X : WOv Pb *> X = D7 (Vpl Pb) (tc tE *> X).
Proof. unfold D7, WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. Qed.
Theorem e13_turn Pb Wa rhoa na Wb rhob nb P1 sf cE U inc lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> rhoa < Lp Pb ->
  ChildCertU Pb rhob (3 * rhoa + na + 2) P1 sf cE U inc ->
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + (cE + G2))) *> Z ->
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (inc + (3 + nb)) (enc (phiO P1 sf)) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr HC HU Hg HZ.
  eapply progress_trans; [exact (e13_turnE Pb Wa rhoa na Wb rhob nb (ls lb K0) Ktop W0 r0 (cE + G2) Z HK HW Ha Hb Hr HZ)|].
  rewrite WOv_D7.
  exact (HC lb K0 (3 + nb) G2 g Z HU Hg).
Qed.
Theorem walk_blocks Bs : forall W r, lin3w_wipe.startsPO' W = true -> Forall (fun X => (2 <= X)%N) Bs ->
  rs (tl0 (lin3w_episodes.fw (btoks Bs) W)) r = gapsR Bs (rs (tl0 W) r).
Proof.
  induction Bs as [|X Bs IH]; intros W r HW HB; [reflexivity|].
  inversion HB as [|x y HX HB']; subst.
  cbn [btoks flat_map app]. fold (btoks Bs).
  change (lin3w_episodes.fw (2 :: N.to_nat X :: btoks Bs) W)
    with (lin3w_episodes.fw (btoks Bs) (wstep (N.to_nat X) (wstep 2 W))).
  rewrite IH by (try exact HB'; apply lin3w_wipe.startsPO'_wstep; lia).
  cbn [gapsR]. f_equal.
  rewrite lin3s3_ret.rs_tl0_wstep by (try lia; apply lin3w_wipe.startsPO'_wstep; lia).
  rewrite lin3s3_ret.rs_tl0_wstep by (try lia; exact HW).
  replace (N.to_nat X - 2) with (N.to_nat (X - 2)) by lia. reflexivity.
Qed.
Theorem e13_trail Ke X0 Xs W0 r0 : Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Forall (fun X => (2 <= X)%N) (X0 :: Xs) ->
  rs (tl0 (lin3w_episodes.fw (Ke ++ btoks (rev (X0 :: Xs))) W0)) r0 =
  [S0]^^(N.to_nat (X0 - 2)) *> trailR (map (fun X => (X - 2)%N) Xs) ([S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HK HW HB. rewrite lin3d0_closure.fw_app.
  rewrite walk_blocks by (try (apply lin3d38_level0.startsPO'_fw; exact HW); apply Forall_rev; exact HB).
  apply gapsR_trail.
Qed.
Lemma btoks_ge2 Bs : Forall (fun X => (2 <= X)%N) Bs -> Forall (le 2) (btoks Bs).
Proof.
  induction 1 as [|X Bs HX _ IH]; [constructor|]. cbn [btoks flat_map app]. fold (btoks Bs).
  constructor; [lia|]. constructor; [lia | exact IH].
Qed.
