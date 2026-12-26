From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3c3_marker lin3d25_train lin3d26_debris lin3d26_walk lin3d26_orbit.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma fw_app_r K : forall A V, A <> [] -> fw K (A ++ V) = fw K A ++ V.
Proof.
  induction K as [|t K IH]; intros A V HA; [reflexivity|].
  rewrite !fw_cons. unfold wstep. rewrite (tl0_app A V HA).
  replace (repeat Tp (t - 2) ++ T1 :: tl0 A ++ V) with ((repeat Tp (t - 2) ++ T1 :: tl0 A) ++ V)
    by (rewrite <- app_assoc; reflexivity).
  apply IH. intro E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
Qed.
Theorem walk_dstk_x m Ms K1 K' W l r : lin3w_wipe.startsPO' W = true -> Forall (le 2) K1 ->
  lin3w_wipe.CHr l (dstk (m :: Ms) ++ K1 ++ K') W r -[tm]->*
  ls l K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S m))) ([S0] *> trainR (map S Ms) (mk6 *> rs (tl0 W) r)).
Proof.
  intros HW HK. rewrite app_assoc.
  eapply evstep_trans; [apply walk_stack; [apply Forall_app; split; [apply dstk_ge2 | exact HK] | exact HW]|].
  unfold lin3w_wipe.CHr. rewrite lin3d26_walk.fw_app, fw_dstk, (fw_app_r K1 (repeat Tp (S m)) (T1 :: T0 :: body Ms W)) by discriminate.
  rewrite rs_app. cbn [rs rc]. rewrite <- rs_body.
  apply evstep_refl.
Qed.
Theorem walk_top_dstk_x Ktop m Ms K1 K' W l r : Forall (le 2) Ktop -> Forall (le 2) K1 -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr l (Ktop ++ dstk (m :: Ms) ++ K1 ++ K') W r -[tm]->*
    ls l K' {{C}}> [S1;S0] *> rs (fw K1 (repeat Tp (S m))) ([S0] *> trainR (map S Ms) (mk6 *> rs (tl0 (fw Ktop W)) r)).
Proof.
  intros HT HK HW. eapply evstep_trans; [apply walk_stack; [exact HT | exact HW]|].
  exact (walk_dstk_x m Ms K1 K' (fw Ktop W) l r (lin3d26_orbit.startsPO'_fw Ktop W HT HW) HK).
Qed.
Lemma rs_rep m X : rs (repeat Tp m) X = [S0]^^m *> X.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repeat rs rc]. rewrite IH. reflexivity. Qed.
Lemma zeros_r m X : [S0]^^m *> [S0] *> X = [S0]^^(S m) *> X.
Proof. change ([S0] *> X) with (S0 >> X). rewrite lin3w_episodes.zeros_snoc'. reflexivity. Qed.
