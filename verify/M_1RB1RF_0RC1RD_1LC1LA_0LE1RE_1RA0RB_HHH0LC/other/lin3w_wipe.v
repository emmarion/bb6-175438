From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
From Coq Require Import List Arith Lia.
Import ListNotations.
Definition CHr l K W r := ls l K {{C}}> [1;0] *> rs W r.
Definition CBr l K W r := ls l K {{B}}> rs W r.
Definition cfgr l0 n X r := CHr (base l0 n) [] X r.
Ltac st1 := eapply multistep_S; [first [eapply step_left; reflexivity | eapply step_right; reflexivity] | cbn].
Lemma c_wipe1 : forall l r, l <* [1] {{C}}> [1] *> r -[tm]->> 3 / l {{C}}> [1;0] *> r.
Proof. intros l r. cbn. st1. st1. st1. apply multistep_0. Qed.
Lemma lpow1_snoc m (l : side) : l <* [1]^^(S m) = (l <* [1]) <* [1]^^m.
Proof.
  change (l <* [1]^^(S m)) with ([1]^^(S m) *> l).
  change ((l <* [1]) <* [1]^^m) with ([1]^^m *> [1] *> l).
  rewrite <- Str_app_assoc, lpow_shift. reflexivity.
Qed.
Theorem wipe m : forall l r,
  l <* [1]^^m {{C}}> [1] *> r -[tm]->> (3 * m) / l {{C}}> [1] *> [0]^^m *> r.
Proof.
  induction m as [|m IH]; intros l r.
  - apply multistep_0.
  - rewrite lpow1_snoc.
    replace (3 * S m) with (3 * m + 3) by lia.
    eapply multistep_trans.
    + apply (IH (l <* [1]) r).
    + replace ([1] *> [0]^^(S m) *> r) with ([1;0] *> [0]^^m *> r).
      * apply (c_wipe1 l ([0]^^m *> r)).
      * reflexivity.
Qed.
Corollary wipe_ev m l r : l <* [1]^^m {{C}}> [1] *> r -[tm]->* l {{C}}> [1] *> [0]^^m *> r.
Proof. eapply without_counter. apply wipe. Qed.
Lemma c_chain1 : forall l r, l <* [0] {{C}}> [0] *> r -[tm]->> 1 / l {{C}}> [0;1] *> r.
Proof.
  intros l r. cbn. st1. apply multistep_0.
Qed.
Theorem chain m : forall l r,
  l <* [0]^^m {{C}}> [0] *> r -[tm]->> m / l {{C}}> [0] *> [1]^^m *> r.
Proof.
  induction m as [|m IH]; intros l r.
  - apply multistep_0.
  - apply (multistep_trans tm 1 m _ ([0]^^m *> l {{C}}> [0;1] *> r)).
    + apply (c_chain1 ([0]^^m *> l) r).
    + replace ([1]^^(S m) *> r) with ([1]^^m *> [1] *> r)
        by (rewrite <- Str_app_assoc, lpow_shift; reflexivity).
      apply (IH l ([1] *> r)).
Qed.
Definition startsPO' (W : list rt) : bool := match W with Tp :: _ | T1 :: _ => true | _ => false end.
Lemma rs_tl0r X r : startsPO' X = true -> rs X r = 0 >> rs (tl0 X) r.
Proof. destruct X as [|[] X]; cbn; intro H; try discriminate; reflexivity. Qed.
Lemma st_hole_r l K t W r : CHr l (t :: K) W r -[tm]->* CBr l (S t :: K) (Tp :: W) r.
Proof. unfold CHr, CBr. cbn [rs rc ls]. apply (c_hole (ls l K <* [1]^^t) (rs W r)). Qed.
Lemma st_turn_r l L m X r : startsPO' X = true ->
  CBr l ((3 + m) :: L) (Tp :: X) r -[tm]->* CHr l L (repeat Tp m ++ T1 :: tl0 X) r.
Proof.
  intro H. unfold CBr, CHr. cbn [rs rc]. rewrite (rs_tl0r X r H), rs_repP. cbn [rs rc].
  eapply evstep_trans.
  - apply (c_turn (ls l L <* [1]^^m) (rs (tl0 X) r)).
  - apply (desc m (ls l L) ([0;1;1;1] *> rs (tl0 X) r)).
Qed.
Lemma startsPO'_wstep t W : 2 <= t -> startsPO' (wstep t W) = true.
Proof. intro H. unfold wstep. destruct (t - 2) eqn:E; reflexivity. Qed.
Lemma walk_step_r l t K W r : 2 <= t -> startsPO' W = true ->
  CHr l (t :: K) W r -[tm]->* CHr l K (wstep t W) r.
Proof.
  intros Ht HW. eapply evstep_trans; [apply st_hole_r|].
  replace (S t) with (3 + (t - 2)) by lia. apply st_turn_r. exact HW.
Qed.
Fixpoint walk2 (K : list nat) (W : list rt) : list nat * list rt :=
  match K with
  | [] => ([], W)
  | t :: K' => if 2 <=? t then walk2 K' (wstep t W) else (K, W)
  end.
Theorem walk2_sound K : forall W l r, startsPO' W = true ->
  CHr l K W r -[tm]->* CHr l (fst (walk2 K W)) (snd (walk2 K W)) r.
Proof.
  induction K as [|t K IH]; intros W l r HW; cbn [walk2].
  - apply evstep_refl.
  - destruct (2 <=? t) eqn:Ht.
    + apply Nat.leb_le in Ht. eapply evstep_trans; [apply walk_step_r; assumption|].
      apply IH. apply startsPO'_wstep. exact Ht.
    + apply evstep_refl.
Qed.
Lemma walk2_app K1 K2 W : Forall (le 2) K1 -> walk2 (K1 ++ K2) W = walk2 K2 (fold_left (fun W t => wstep t W) K1 W).
Proof.
  revert W. induction K1 as [|t K1 IH]; intros W HF; cbn [walk2 app fold_left].
  - reflexivity.
  - inversion HF; subst. replace (2 <=? t) with true by (symmetry; apply Nat.leb_le; assumption).
    apply IH. assumption.
Qed.
Theorem resume_parent l0 np Kp Ktop W r :
  Forall (le 2) Ktop -> Forall (le 2) Kp -> startsPO' W = true ->
  CHr l0 (Ktop ++ Kp ++ [O; np]) W r -[tm]->*
    cfgr l0 np (fold_left (fun W t => wstep t W) (Ktop ++ Kp) W) r.
Proof.
  intros H1 H2 HW.
  eapply evstep_trans; [apply walk2_sound; exact HW|].
  rewrite app_assoc, walk2_app by (apply Forall_app; split; assumption).
  cbn [walk2 Nat.leb]. apply evstep_refl.
Qed.
Theorem resume_leftend K W r :
  Forall (le 2) K -> startsPO' W = true ->
  CHr 0inf K W r -[tm]->* CHr 0inf [] (fold_left (fun W t => wstep t W) K W) r.
Proof.
  intros H HW.
  eapply evstep_trans; [apply walk2_sound; exact HW|].
  replace (walk2 K W) with (walk2 (K ++ []) W) by (rewrite app_nil_r; reflexivity).
  rewrite walk2_app by assumption. cbn [walk2 fst snd]. apply evstep_refl.
Qed.
