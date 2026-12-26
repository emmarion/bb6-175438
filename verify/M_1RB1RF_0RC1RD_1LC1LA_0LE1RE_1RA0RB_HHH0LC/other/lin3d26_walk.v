From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3c3_marker lin3d25_train lin3d26_debris.
From Coq Require Import List Arith Lia.
Import ListNotations.
Definition fw := lin3w_episodes.fw.
Lemma fw_app K1 K2 W : fw (K1 ++ K2) W = fw K2 (fw K1 W).
Proof. unfold fw, lin3w_episodes.fw. rewrite fold_left_app. reflexivity. Qed.
Lemma fw_cons t K W : fw (t :: K) W = fw K (wstep t W).
Proof. reflexivity. Qed.
Fixpoint body (Ms : list nat) (W : list rt) : list rt :=
  match Ms with [] => tl0 W | m :: Ms' => repeat Tp m ++ T1 :: T0 :: body Ms' W end.
Theorem fw_dstk Ms : forall m W, fw (dstk (m :: Ms)) W = repeat Tp (S m) ++ T1 :: T0 :: body Ms W.
Proof.
  induction Ms as [|m' Ms IH]; intros m W.
  - reflexivity.
  - replace (dstk (m :: m' :: Ms)) with (dstk (m' :: Ms) ++ [2%nat; (3 + m)%nat]) by reflexivity.
    rewrite fw_app, IH. cbn [fw lin3w_episodes.fw fold_left].
    unfold wstep. replace (2 - 2)%nat with 0%nat by lia. replace (3 + m - 2)%nat with (S m) by lia.
    cbn [repeat app tl0]. reflexivity.
Qed.
Lemma rs_body Ms W r : mk6 *> rs (body Ms W) r = trainR (map S Ms) (mk6 *> rs (tl0 W) r).
Proof.
  induction Ms as [|m Ms IH]; [reflexivity|].
  cbn [body map trainR]. rewrite rs_repP. cbn [rs rc].
  rewrite <- IH. f_equal.
  change ([1;1;1] *> [1;1;1] *> rs (body Ms W) r) with (mk6 *> rs (body Ms W) r).
  change ([0;1;1;1] *> [1;1;1] *> rs (body Ms W) r) with (0 >> mk6 *> rs (body Ms W) r).
  rewrite zeros_snoc. reflexivity.
Qed.
Theorem fw_dstk_rs m Ms W r :
  rs (fw (dstk (m :: Ms)) W) r = [S0]^^(2 + m) *> trainR (map S Ms) (mk6 *> rs (tl0 W) r).
Proof.
  rewrite fw_dstk, rs_repP. cbn [rs rc]. rewrite <- rs_body.
  change ([0;1;1;1] *> [1;1;1] *> rs (body Ms W) r) with (0 >> mk6 *> rs (body Ms W) r).
  rewrite zeros_snoc. reflexivity.
Qed.
Theorem walk_stack K : Forall (le 2) K -> forall K' W l r, lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr l (K ++ K') W r -[tm]->* lin3w_wipe.CHr l K' (fw K W) r.
Proof.
  induction K as [|t K IH]; intros HK K' W l r HW.
  - apply evstep_refl.
  - inversion HK as [|? ? Ht HK']; subst. cbn [app].
    eapply evstep_trans; [apply lin3w_wipe.walk_step_r; [exact Ht | exact HW]|].
    rewrite fw_cons. apply IH; [exact HK'|]. apply lin3w_wipe.startsPO'_wstep. exact Ht.
Qed.
Lemma tl0_app Pre V : Pre <> [] -> tl0 (Pre ++ V) = tl0 Pre ++ V.
Proof. destruct Pre as [|[] Pre]; intro H; [contradiction| reflexivity | reflexivity | reflexivity]. Qed.
