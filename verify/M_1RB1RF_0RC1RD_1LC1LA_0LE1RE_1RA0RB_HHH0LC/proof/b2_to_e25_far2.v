(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w_wipe.
Import lin3r_rules lin3r_round.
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
End lin3w_wipe.

Module lin3b2_rle.
Import lin3r_rules lin3w_wipe.
Definition run := (Sym * N)%type.
Fixpoint den (LL : list run) (r : side) : side :=
  match LL with [] => r | (b, n) :: L' => [b]^^(N.to_nat n) *> den L' r end.
Definition rcfg := (Q * list run * Sym * list run)%type.
Definition denote (c : rcfg) : Q * tape :=
  let '(q, LL, s, RR) := c in (q, (den LL 0inf, s, den RR 0inf)).
Lemma denote_eq q LL s RR : denote (q, LL, s, RR) = (q, (den LL 0inf, s, den RR 0inf)).
Proof. reflexivity. Qed.
Definition sym_eqb (a b : Sym) : bool :=
  match a, b with S0, S0 | S1, S1 => true | _, _ => false end.
Lemma sym_eqb_true a b : sym_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Lemma app_lpow_add (b : Sym) m k (r : side) : [b]^^m *> [b]^^k *> r = [b]^^(m + k) *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
Lemma zeros_inf m : [0]^^m *> 0inf = 0inf.
Proof.
  induction m as [|m IH]; [reflexivity|].
  cbn [lpow app Str_app]. rewrite IH. symmetry. apply const_unfold.
Qed.
Lemma lpow_S_cons (b : Sym) m (r : side) : [b]^^(S m) *> r = b >> [b]^^m *> r.
Proof. reflexivity. Qed.
Definition pushn (b : Sym) (n : N) (LL : list run) : list run :=
  match n with
  | N0 => LL
  | _ =>
    match LL with
    | [] => match b with S0 => [] | S1 => [(S1, n)] end
    | (b', k) :: L' => if sym_eqb b b' then (b', (n + k)%N) :: L' else (b, n) :: LL
    end
  end.
Lemma pushn_den b n LL : den (pushn b n LL) 0inf = [b]^^(N.to_nat n) *> den LL 0inf.
Proof.
  destruct n as [|p]; [reflexivity|].
  unfold pushn. destruct LL as [|[b' k] L'].
  - destruct b; cbn [den]; [symmetry; apply zeros_inf|reflexivity].
  - destruct (sym_eqb b b') eqn:E; [|reflexivity].
    apply sym_eqb_true in E. subst b'. cbn [den].
    rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Fixpoint pop (LL : list run) : Sym * list run :=
  match LL with
  | [] => (S0, [])
  | (b, N0) :: L' => pop L'
  | (b, Npos xH) :: L' => (b, L')
  | (b, Npos p) :: L' => (b, (b, Npos (Pos.pred p)) :: L')
  end.
Lemma to_nat_pred p : p <> xH -> N.to_nat (Npos p) = S (N.to_nat (Npos (Pos.pred p))).
Proof.
  intro H. cbn [N.to_nat]. pose proof (Pos.succ_pred p H) as E.
  rewrite <- E at 1. rewrite Pos2Nat.inj_succ. reflexivity.
Qed.
Lemma pop_den LL : den LL 0inf = fst (pop LL) >> den (snd (pop LL)) 0inf.
Proof.
  induction LL as [|[b [|p]] LL IH].
  - apply const_unfold.
  - exact IH.
  - destruct p as [p|p|]; cbn [pop fst snd den].
    + rewrite <- lpow_S_cons. rewrite (to_nat_pred p~1) by discriminate. reflexivity.
    + rewrite <- lpow_S_cons. rewrite (to_nat_pred p~0) by discriminate. reflexivity.
    + reflexivity.
Qed.
Definition step1 (c : rcfg) : option rcfg :=
  let '(q, LL, s, RR) := c in
  match tm (q, s) with
  | None => None
  | Some (s', L, q') => let p := pop LL in Some (q', snd p, fst p, pushn s' 1 RR)
  | Some (s', R, q') => let p := pop RR in Some (q', pushn s' 1 LL, fst p, snd p)
  end.
Lemma step_left_rle q s s' q' LL RR : tm (q, s) = Some (s', L, q') ->
  denote (q, LL, s, RR) -[tm]-> denote (q', snd (pop LL), fst (pop LL), pushn s' 1 RR).
Proof.
  intro Ht. rewrite !denote_eq, pushn_den. rewrite (pop_den LL) at 1.
  exact (step_left (l := fst (pop LL) >> den (snd (pop LL)) 0inf) (r := den RR 0inf) Ht).
Qed.
Lemma step_right_rle q s s' q' LL RR : tm (q, s) = Some (s', R, q') ->
  denote (q, LL, s, RR) -[tm]-> denote (q', pushn s' 1 LL, fst (pop RR), snd (pop RR)).
Proof.
  intro Ht. rewrite !denote_eq, pushn_den. rewrite (pop_den RR) at 1.
  exact (step_right (l := den LL 0inf) (r := fst (pop RR) >> den (snd (pop RR)) 0inf) Ht).
Qed.
Lemma step1_sound c c' : step1 c = Some c' -> denote c -[tm]-> denote c'.
Proof.
  destruct c as [[[q LL] s] RR]. unfold step1.
  destruct (tm (q, s)) as [[[s' []] q']|] eqn:Ht; intro H; try discriminate;
    injection H as <-; [apply step_left_rle|apply step_right_rle]; exact Ht.
Qed.
Definition macro (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, (S1, Npos p) :: L', S1, RR) => Some ((C, L', S1, pushn S0 (Npos p) RR), (3 * Npos p)%N)
  | (C, (S0, Npos p) :: L', S0, RR) => Some ((C, L', S0, pushn S1 (Npos p) RR), Npos p)
  | _ => match step1 c with Some c' => Some (c', 1%N) | None => None end
  end.
Lemma chain_rle p LL RR :
  denote (C, (S0, Npos p) :: LL, S0, RR) -[tm]->> N.to_nat (Npos p) / denote (C, LL, S0, pushn S1 (Npos p) RR).
Proof.
  rewrite !denote_eq. cbn [den]. rewrite pushn_den.
  apply (chain (N.to_nat (Npos p)) (den LL 0inf) (den RR 0inf)).
Qed.
Lemma wipe_rle p LL RR :
  denote (C, (S1, Npos p) :: LL, S1, RR) -[tm]->> N.to_nat (3 * Npos p) / denote (C, LL, S1, pushn S0 (Npos p) RR).
Proof.
  rewrite !denote_eq. cbn [den]. rewrite pushn_den.
  rewrite N2Nat.inj_mul. change (N.to_nat 3) with 3.
  apply (wipe (N.to_nat (Npos p)) (den LL 0inf) (den RR 0inf)).
Qed.
Lemma Some_pair_inj {X Y} (a a' : X) (b b' : Y) : Some (a, b) = Some (a', b') -> a = a' /\ b = b'.
Proof. intro H. injection H. auto. Qed.
Lemma macro_sound c c' n : macro c = Some (c', n) -> denote c -[tm]->> N.to_nat n / denote c'.
Proof.
  intro H.
  assert (Hs : forall c0, step1 c0 = Some c' -> n = 1%N -> denote c0 -[tm]->> N.to_nat n / denote c').
  { intros c0 H1 H2. subst n. eapply multistep_S; [apply step1_sound; exact H1|apply multistep_0]. }
  destruct c as [[[q LL] s] RR].
  destruct q, s; unfold macro in H;
    try (destruct (step1 _) eqn:E; inversion H; subst; apply (Hs _ E); reflexivity).
  - destruct LL as [|[[] [|p]] L'];
      try (destruct (step1 _) eqn:E; inversion H; subst; apply (Hs _ E); reflexivity).
    apply Some_pair_inj in H. destruct H as [<- <-]. apply chain_rle.
  - destruct LL as [|[[] [|p]] L'];
      try (destruct (step1 _) eqn:E; inversion H; subst; apply (Hs _ E); reflexivity).
    apply Some_pair_inj in H. destruct H as [<- <-]. apply wipe_rle.
Qed.
Fixpoint iterP (p : positive) (f : rcfg * N -> rcfg * N) (x : rcfg * N) : rcfg * N :=
  match p with
  | xH => f x
  | xO p' => iterP p' f (iterP p' f x)
  | xI p' => f (iterP p' f (iterP p' f x))
  end.
Definition rc0 : rcfg := (A, [], S0, []).
Lemma denote_rc0 : denote rc0 = c0.
Proof. reflexivity. Qed.
End lin3b2_rle.

Module lin3c3_cells.
Import lin3r_rules.
Lemma c_m1 : forall l r, l <* <[1;0] {{B}}> [1;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                         l {{C}}> [1;0;0;0;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m11_1 : forall l r, l {{B}}> [1;1;0;1;1;1;1;1;1] *> r -[tm]->* l {{C}}> [1;0;0;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m11_2 : forall l r, l {{B}}> [1;1;0;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                            l {{C}}> [1;0;0;0;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m11_3 : forall l r, l {{B}}> [1;1;0;0;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                            l {{C}}> [1;0;0;0;0;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m011_1 : forall l r, l {{B}}> [0;1;1;0;1;1;1;1;1;1] *> r -[tm]->* l {{C}}> [1;0;0;0;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m011_2 : forall l r, l {{B}}> [0;1;1;0;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                             l {{C}}> [1;0;0;0;0;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m011_3 : forall l r, l {{B}}> [0;1;1;0;0;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                             l {{C}}> [1;0;0;0;0;0;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
End lin3c3_cells.

Module lin3g_lang2.
Import lin3r_round.
Fixpoint bodyA (w : list rt) : bool :=
  match w with
  | [] => true
  | T0 :: w' => bodyA w'
  | T1 :: w' => bodyA w'
  | Tp :: w' => match w' with [] => false | _ => bodyA w' end
  end.
Definition LangA (X : list rt) : bool := match X with Tp :: T1 :: w => bodyA w | _ => false end.
Lemma bodyA_rep m w : bodyA w = true -> bodyA (repeat Tp m ++ T1 :: w) = true.
Proof. induction m as [|m IH]; intro H; [exact H|]. cbn [repeat app bodyA]. destruct m; exact (IH H). Qed.
Lemma bodyA_tail x w : bodyA (x :: w) = true -> bodyA w = true.
Proof. destruct x; cbn [bodyA]; auto. destruct w; [discriminate | auto]. Qed.
End lin3g_lang2.

Module lin3c3_marker.
Import lin3r_rules lin3r_round lin3r_count lin3t_round lin3t_count lin3g_lang2 lin3c3_cells.
Definition mk6 : list Sym := [1;1;1;1;1;1].
Definition dgt (d : nat) : list rt := match d with O => [T0] | S k => repeat Tp k ++ [T1] end.
Lemma rs_dgt d r : rs (dgt d) r = [0]^^d *> [1;1;1] *> r.
Proof.
  destruct d as [|k]; [reflexivity|]. cbn [dgt]. rewrite rs_repP. cbn [rs rc].
  change ([0;1;1;1] *> r) with (0 >> [1;1;1] *> r). rewrite zeros_snoc. reflexivity.
Qed.
Definition idw (T : tailT) (g : nat) : option (list rt * tailT) :=
  match T, g with
  | tE, _ => Some (dgt g ++ [T0], tE)
  | t1, O => Some ([T0; T0], t1)
  | t11, O => Some ([T0; T0], t11)
  | t011, O => Some ([T1; T0], t11)
  | t0011, O => Some ([Tp; T1; T0], t11)
  | _, _ => None
  end.
Theorem mark_ident X T g Z T' l0 n r : idw T g = Some (Z, T') ->
  cfgR l0 n X (tc T *> [0]^^g *> mk6 *> r) = cfgR l0 n (X ++ Z) (tc T' *> r).
Proof.
  intro H. unfold cfgR, CHr. rewrite rs_app.
  destruct T; [|destruct g as [|g]; try discriminate ..]; cbn [idw] in H; inversion H; subst.
  - rewrite rs_app, rs_dgt. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Lemma zeros_S m (r : side) : [0]^^(S m) *> r = [0]^^m *> 0 >> r.
Proof. rewrite zeros_snoc. reflexivity. Qed.
Lemma ep_t1_g1 l m K r :
  CBr l (S m :: K) [] ([1;0] *> mk6 *> [0;0;0;0] *> r) -[tm]->*
  CHr l K (repeat Tp (S m) ++ [T1; T0; T0]) ([1] *> r).
Proof.
  unfold CBr, CHr. cbn [ls rs].
  change (ls l K <* [1]^^(S m) <* [0]) with ((ls l K <* [1]^^m) <* <[1;0]).
  eapply evstep_trans; [apply (c_m1 (ls l K <* [1]^^m) r)|].
  change ([1;0;0;0;1;1;1;1;1;1;1;1;1;1] *> r) with ([1;0] *> [0;0;1;1;1;1;1;1;1;1;1;1] *> r).
  eapply evstep_trans; [apply desc|].
  rewrite rs_repP. cbn [rs rc]. rewrite zeros_S. cbn [Str_app]. apply evstep_refl.
Qed.
Definition v2W (T : tailT) (g : nat) : option (list rt * tailT * nat) :=
  match T, g with
  | t11, S O => Some ([Tp; Tp; T1], t1, O)
  | t11, 2 => Some (repeat Tp 5 ++ [T1; T0], tE, 4)
  | t11, 3 => Some (repeat Tp 6 ++ [T1; T0], tE, 4)
  | t011, S O => Some ([Tp; Tp; Tp; T1], t1, O)
  | t011, 2 => Some (repeat Tp 6 ++ [T1; T0], tE, 4)
  | t011, 3 => Some (repeat Tp 7 ++ [T1; T0], tE, 4)
  | _, _ => None
  end.
Lemma ep_v2 T g W0 T' c l K r : v2W T g = Some (W0, T', c) ->
  CBr l K [] (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->* CHr l K W0 (tc T' *> r).
Proof.
  intro H. unfold CBr, CHr. destruct T; try discriminate; destruct g as [|[|[|[|g]]]]; try discriminate;
  cbn [v2W] in H; inversion H; subst; cbn [rs repeat app rc tc lpow mk6 Str_app].
  - pose proof (c_m11_1 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m11_2 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m11_3 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m011_1 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m011_2 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m011_3 (ls l K) r) as E. cbn [Str_app] in E. exact E.
Qed.
Lemma v2W_sPO T g W0 T' c : v2W T g = Some (W0, T', c) -> sPO W0.
Proof.
  intro H. destruct T; try discriminate; destruct g as [|[|[|[|g]]]]; try discriminate;
  cbn [v2W] in H; inversion H; subst; eexists; right; reflexivity.
Qed.
Definition omap3 (o : option (list rt)) (T : tailT) (c : nat) : option (list rt * tailT * nat) :=
  match o with Some Y => Some (Y, T, c) | None => None end.
Definition mend (K : list nat) (T : tailT) (g : nat) : option (list rt * tailT * nat) :=
  match T with
  | t1 =>
    match g, K with
    | S O, S m :: K' => omap3 (walk K' (repeat Tp (S m) ++ [T1; T0; T0])) t1 4
    | 2, 2 :: s :: K' => omap3 (walk (3 :: 3 :: S s :: K') [T1]) t1 4
    | 2, S (S (S m)) :: K' => omap3 (walk K' (repeat Tp m ++ [T1; T0; T0])) t1 O
    | 3, 2 :: s :: K' => omap3 (walk (S s :: K') (repeat Tp 3 ++ [T1; T0; T0])) t1 4
    | _, _ => None
    end
  | t11 | t011 => match v2W T g with Some (W0, T', c) => omap3 (walk K W0) T' c | None => None end
  | t0011 =>
    match K with
    | 2 :: s :: K' => match v2W t11 g with Some (W0, T', c) => omap3 (walk (3 :: S s :: K') W0) T' c | None => None end
    | _ => None
    end
  | tE => None
  end.
Definition mcontact (X : list rt) (T : tailT) (g : nat) : option (list rt * tailT * nat) :=
  match X with
  | Tp :: T1 :: W => match sweepE [3] W with End K => mend K T g | _ => None end
  | _ => None
  end.
Lemma omap3_inv o T c Y T' c' : omap3 o T c = Some (Y, T', c') -> o = Some Y /\ T' = T /\ c' = c.
Proof. destruct o; cbn; intro H; inversion H; auto. Qed.
Lemma mend_sound K T g Y T' c l r : mend K T g = Some (Y, T', c) ->
  CBr l K [] (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->* CHr l [] Y (tc T' *> r).
Proof.
  intro H. destruct T; cbn [mend] in H; try discriminate.
  -
    destruct g as [|[|[|[|g]]]]; try discriminate.
    +
      destruct K as [|[|m] K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
      eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO _ _))].
      cbn [tc lpow app Str_app]. apply (ep_t1_g1 l m K' r).
    +
      destruct K as [|[|[|[|m]]] K']; try discriminate.
      *
        destruct K' as [|s K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
        eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO 0 _))].
        change (tc t1 *> [0]^^2 *> mk6 *> [0]^^4 *> r) with ([1;0;0] *> mk6 *> [0;0;0;0] *> r).
        eapply evstep_trans; [apply st_merge1|].
        change (CBr l (3 :: S s :: K') [] ([1] *> mk6 *> [0;0;0;0] *> r))
          with (CBr l (3 :: S s :: K') [T0; T0] ([1] *> [0;0;0;0] *> r)).
        eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|].
        change ([1] *> [0;0;0;0] *> r) with ([1;0;0] *> [0;0] *> r).
        eapply evstep_trans; [apply st_merge1|].
        apply (st_turn1 l (3 :: 3 :: S s :: K') 0 r).
      *
        apply omap3_inv in H as [Hw [-> ->]].
        eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO _ _))].
        change (tc t1 *> [0]^^2 *> mk6 *> [0]^^0 *> r) with ([1;0;0] *> mk6 *> r).
        eapply evstep_trans; [apply (st_turn1 l K' m (mk6 *> r))|].
        unfold CHr, mk6. rewrite !rs_app. cbn [rs rc tc Str_app]. apply evstep_refl.
    +
      destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
      apply omap3_inv in H as [Hw [-> ->]].
      eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO _ _))].
      change (tc t1 *> [0]^^3 *> mk6 *> [0]^^4 *> r) with ([1;0;0] *> [0] *> mk6 *> [0;0;0;0] *> r).
      eapply evstep_trans; [apply st_merge1|].
      change ([1] *> [0] *> mk6 *> [0;0;0;0] *> r) with ([1;0] *> mk6 *> [0;0;0;0] *> r).
      apply (ep_t1_g1 l 2 (S s :: K') r).
  -
    destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    eapply evstep_trans; [apply (ep_v2 _ _ _ _ _ l K r Hv)|].
    apply (walk_soundr _ _ _ _ _ Hw (v2W_sPO _ _ _ _ _ Hv)).
  -
    destruct (v2W t011 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    eapply evstep_trans; [apply (ep_v2 _ _ _ _ _ l K r Hv)|].
    apply (walk_soundr _ _ _ _ _ Hw (v2W_sPO _ _ _ _ _ Hv)).
  -
    destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
    destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (v2W_sPO _ _ _ _ _ Hv))].
    change (tc t0011 *> [0]^^g *> mk6 *> [0]^^c0 *> r) with ([0;0] *> (tc t11 *> [0]^^g *> mk6 *> [0]^^c0 *> r)).
    eapply evstep_trans; [apply st_merge_end|].
    apply (ep_v2 _ _ _ _ _ l _ r Hv).
Qed.
Theorem mcontact_sound X T g Y T' c l0 n r : mcontact X T g = Some (Y, T', c) ->
  cfgR l0 n X (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc T' *> r).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [mcontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K' W' | K |] eqn:Hs; try discriminate.
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [apply (sweepE_end W [3] K _ _ Hs)|].
  apply (mend_sound _ _ _ _ _ _ _ _ H).
Qed.
Lemma walk_some K : forall W, Forall (le 2) K -> nz W = true -> exists Y, walk K W = Some Y.
Proof.
  induction K as [|t K IH]; intros W HF HW; [eexists; reflexivity|].
  inversion HF as [|? ? Ht HF']; subst. cbn [walk]. rewrite HW.
  replace (2 <=? t) with true by (symmetry; apply Nat.leb_le; exact Ht). cbn [andb].
  apply IH; [exact HF'|]. unfold wstep. destruct (t - 2); reflexivity.
Qed.
Lemma end_stack W K : sweepE [3] W = End K -> Forall (le 2) K.
Proof.
  intro H. destruct (sweepE_q_end (0%Z, 1%Z) W [3] K ltac:(repeat constructor) H) as [_ HF]. exact HF.
Qed.
Lemma sweepE_app_aux n : forall W, length W <= n -> forall K K' Z, sweepE K W = End K' -> sweepE K (W ++ Z) = sweepE K' Z.
Proof.
  induction n as [|n IH]; intros W Hlen K K' Z H.
  - destruct W; [|cbn in Hlen; lia]. cbn in H. inversion H; subst. reflexivity.
  - destruct W as [|x W]; [cbn in H; inversion H; subst; reflexivity|].
    destruct x.
    + destruct W as [|y W]; [discriminate|].
      destruct y; cbn [sweepE app] in H |- *.
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2); [|discriminate]. destruct K as [|s K]; [discriminate|].
        apply (IH W); [cbn in Hlen; lia | exact H].
      * apply (IH W); [cbn in Hlen; lia | exact H].
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2); [|discriminate]. destruct K as [|s K]; [discriminate|].
        apply (IH W); [cbn in Hlen; lia | exact H].
    + cbn [sweepE app] in H |- *. apply (IH W); [cbn in Hlen; lia | exact H].
    + cbn [sweepE app] in H |- *. apply (IH W); [cbn in Hlen; lia | exact H].
Qed.
Lemma sweepE_app W K K' Z : sweepE K W = End K' -> sweepE K (W ++ Z) = sweepE K' Z.
Proof. apply (sweepE_app_aux (length W) W (le_n _)). Qed.
Theorem mcontact_t1_g2 W K : sweepE [3] W = End K ->
  mcontact (Tp :: T1 :: W) t1 2 = roundT (Tp :: T1 :: W ++ [Tp; T1; T0]) t1.
Proof.
  intro Hs. pose proof (end_stack W K Hs) as HF. cbn [mcontact roundT]. rewrite Hs, (sweepE_app W [3] K _ Hs).
  destruct K as [|t K]; [reflexivity|]. inversion HF as [|? ? Ht HF']; subst.
  destruct t as [|[|[|m]]]; try lia.
  - destruct K as [|s K]; reflexivity.
  - cbn [mend sweepE Nat.leb]. replace (S (S (S m)) - 3) with m by lia. cbn [app].
    destruct (walk K _); reflexivity.
Qed.
Theorem t1_g0_round X Y T' c l0 n r : roundT (X ++ [T0; T0]) t1 = Some (Y, T', c) ->
  cfgR l0 n X (tc t1 *> [0]^^0 *> mk6 *> [0]^^c *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc T' *> r).
Proof.
  intro H. rewrite (mark_ident X t1 O [T0;T0] t1 l0 n ([0]^^c *> r) eq_refl). apply roundT_sound. exact H.
Qed.
Lemma qf_repTp k A p : qf (repeat Tp k ++ A) p = shiftq (Z.of_nat k * (1 - snd (qf A p))) (qf A p).
Proof.
  induction k as [|k IH]; cbn [repeat app].
  - unfold shiftq. destruct (qf A p); cbn. f_equal; ring.
  - change (qf (Tp :: repeat Tp k ++ A) p) with (qstep Tp (qf (repeat Tp k ++ A) p)). rewrite IH.
    rewrite Nat2Z.inj_succ. unfold shiftq, qstep. destruct (qf A p) as [q e]. simpl fst. simpl snd. f_equal. ring.
Qed.
Lemma QT_end W K p : sweepE [3] W = End K -> qf (Tp :: T1 :: W) p = qf (Tp :: dec K) p.
Proof.
  intro Hs. destruct (sweepE_q_end p W [3] K ltac:(repeat constructor) Hs) as [HV _].
  unfold VBp in HV. rewrite app_nil_r in HV. rewrite HV. reflexivity.
Qed.
Lemma qf_T0T0 : qf [T0; T0] (0%Z, 1%Z) = (0%Z, 4%Z). Proof. reflexivity. Qed.
Lemma shq a b p : shiftq a (shiftq b p) = shiftq (a + b) p.
Proof. unfold shiftq. destruct p; cbn. f_equal. ring. Qed.
Theorem mcontact_q_t1 X g Y T' c : mcontact X t1 g = Some (Y, T', c) ->
  QT Y T' = shiftq (match g with S O => 18 | 2%nat => -9 | _ => 12 end)%Z (QT (X ++ [T0; T0]) t1).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [mcontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K' W' | K |] eqn:Hs; try discriminate.
  pose proof (end_stack W K Hs) as HF.
  unfold QT. change (pT t1) with (0%Z, 1%Z).
  change (Tp :: T1 :: W ++ [T0; T0]) with ((Tp :: T1 :: W) ++ [T0; T0]). rewrite qf_app, (QT_end W K _ Hs), qf_T0T0.
  cbn [mend] in H. destruct g as [|[|[|[|g]]]]; try discriminate.
  - destruct K as [|[|m] K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    inversion HF as [|? ? Ht HF']; subst.
    rewrite (walk_qp _ _ _ _ Hw (rep_sPO _ _)). unfold VHp. change (pT t1) with (0%Z, 1%Z).
    rewrite dec_cons. apply (qf_ctx (Tp :: dec K')).
    replace (tl0 (repeat Tp (S m) ++ [T1; T0; T0])) with (repeat Tp m ++ [T1; T0; T0]) by reflexivity.
    destruct (scases (S m) Ht) as [Hm | [k Hk]].
    + injection Hm as ->. reflexivity.
    + rewrite Hk, Dt3k. replace m with (2 + k) by lia. rewrite (qf_repTp (2 + k)), (qf_repTp k).
      unfold shiftq. cbn [qf fold_right qstep fst snd]. f_equal; lia.
  - assert (H2 : mcontact (Tp :: T1 :: W) t1 2 = Some (Y, T', c)) by (cbn [mcontact]; rewrite Hs; exact H).
    rewrite (mcontact_t1_g2 W K Hs) in H2. pose proof (roundT_q _ _ _ _ _ H2) as HQ. unfold QT in HQ. rewrite HQ.
    change (pT t1) with (0%Z, 1%Z).
    change (Tp :: T1 :: W ++ [Tp; T1; T0]) with ((Tp :: T1 :: W) ++ [Tp; T1; T0]).
    rewrite qf_app, (QT_end W K _ Hs).
    change (qf [Tp; T1; T0] (0%Z, 1%Z)) with (shiftq (-6) (0%Z, 4%Z)). rewrite qf_shift, shq. reflexivity.
  - destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
    apply omap3_inv in H as [Hw [-> ->]].
    assert (Hs2 : 2 <= s) by (inversion HF as [|? ? _ HF']; inversion HF'; assumption).
    rewrite (walk_qp _ _ _ _ Hw (rep_sPO _ _)). unfold VHp. change (pT t1) with (0%Z, 1%Z).
    rewrite !dec_cons. rewrite <- !app_assoc. apply (qf_ctx (Tp :: dec K')).
    cbn [tl0 repeat app].
    destruct (scases s Hs2) as [-> | [k ->]].
    + reflexivity.
    + change (S (3 + k)) with (4 + k). rewrite Dt4k, Dt3k. rewrite <- !app_assoc. cbn [app Dt Nat.eqb].
      rewrite !(qf_repTp k).
      unfold shiftq. cbn [qf fold_right qstep fst snd]. f_equal; lia.
Qed.
Fixpoint goodB (K : list nat) : Prop :=
  match K with [] => False | [b] => 3 <= b | t :: K' => 2 <= t /\ goodB K' end.
Lemma goodB_cons t K : 2 <= t -> goodB K -> goodB (t :: K).
Proof. intros Ht HK. destruct K; [contradiction | split; assumption]. Qed.
Lemma sweepE_goodB_aux n : forall W, length W <= n -> forall K K', goodB K -> sweepE K W = End K' -> goodB K'.
Proof.
  induction n as [|n IH]; intros W Hlen K K' HK H.
  - destruct W; [|cbn in Hlen; lia]. cbn in H. inversion H; subst. exact HK.
  - destruct W as [|x W]; [cbn in H; inversion H; subst; exact HK|].
    destruct x.
    + destruct W as [|y W]; [discriminate|].
      destruct y; cbn [sweepE] in H.
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2) eqn:E2; [|discriminate]. apply Nat.eqb_eq in E2; subst.
        destruct K as [|s K]; [discriminate|].
        refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H).
        destruct K as [|u K].
        -- cbn in HK. destruct HK as [_ HK]. cbn. lia.
        -- cbn in HK |- *. destruct HK as [_ [Hs HK]]. repeat split; try lia. exact HK.
      * refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H). apply goodB_cons; [lia | exact HK].
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2) eqn:E2; [|discriminate]. apply Nat.eqb_eq in E2; subst.
        destruct K as [|s K]; [discriminate|].
        refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H).
        destruct K as [|u K].
        -- cbn in HK. destruct HK as [_ HK]. cbn. lia.
        -- cbn in HK |- *. destruct HK as [_ [Hs HK]]. repeat split; try lia. exact HK.
    + cbn [sweepE] in H. refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H). apply goodB_cons; [lia | exact HK].
    + cbn [sweepE] in H. refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H). apply goodB_cons; [lia | exact HK].
Qed.
Lemma goodB_tl t u K : goodB (t :: u :: K) -> goodB (u :: K).
Proof. intros [_ H]. exact H. Qed.
Lemma goodB_split K : goodB K -> exists Kt b, K = Kt ++ [b] /\ Forall (le 2) Kt /\ 3 <= b.
Proof.
  induction K as [|t K IH]; [contradiction|]. intro H. destruct K as [|u K].
  - exists (@nil nat), t. cbn in H. auto.
  - destruct H as [Ht H]. destruct (IH H) as [Kt [b [E [HF Hb]]]]. exists (t :: Kt), b.
    rewrite E. auto.
Qed.
Lemma bodyA_dec2 K w : Forall (le 2) K -> bodyA w = true -> bodyA (dec K ++ w) = true.
Proof.
  revert w; induction K as [|t K IH]; intros w HF Hw; [exact Hw|].
  inversion HF as [|? ? Ht HF']; subst. cbn [dec]. rewrite <- app_assoc. apply IH; [exact HF'|].
  destruct (scases t Ht) as [-> | [k ->]]; [exact Hw|]. rewrite Dt3k. rewrite <- app_assoc.
  apply bodyA_rep. exact Hw.
Qed.
Lemma bodyA_tl0_rep m w : bodyA w = true -> bodyA (tl0 (repeat Tp m ++ T1 :: w)) = true.
Proof. intro H. destruct m; cbn [repeat app tl0 bodyA]; [exact H | apply bodyA_rep; exact H]. Qed.
Lemma walk_good K W Y : goodB K -> sPO W -> bodyA (tl0 W) = true -> walk K W = Some Y ->
  LangA Y = true \/ (exists Y', Y = Tp :: Tp :: Y') \/ (exists Y', Y = T1 :: Y').
Proof.
  intros HK HS HW Hw. destruct (goodB_split K HK) as [Kt [b [-> [HF Hb]]]].
  rewrite (walk_exact Kt b W HF Hb) in Hw by (destruct HS as [W'' [-> | ->]]; eexists; eauto).
  inversion Hw; subst. rewrite dec_app. cbn [dec app].
  destruct (scases b ltac:(lia)) as [-> | [k ->]]; [lia|]. rewrite Dt3k.
  destruct k as [|k].
  - left. cbn [repeat app LangA]. apply bodyA_dec2; assumption.
  - right; left. eexists. reflexivity.
Qed.
Ltac goodtac := match goal with
  | HK : goodB ?K |- goodB ?K => exact HK
  | HK : goodB (_ :: ?u :: ?K) |- goodB (?u :: ?K) => exact (goodB_tl _ _ _ HK)
  | HK : goodB (_ :: _ :: ?K') |- goodB _ =>
      destruct K' as [|u K']; cbn in HK |- *; [lia | destruct HK as [_ [? HK]]; repeat split; try lia; exact HK]
  end.
Ltac spotac := first [apply rep_sPO | eexists; left; reflexivity | eexists; right; reflexivity].
Ltac bodtac := first [reflexivity | apply bodyA_tl0_rep; reflexivity].
Theorem mcontact_lang X T g Y T' c : mcontact X T g = Some (Y, T', c) ->
  (LangA Y = true \/ (exists Y', Y = Tp :: Tp :: Y') \/ (exists Y', Y = T1 :: Y')) /\ (T' = t1 \/ T' = tE) /\ (c = O \/ c = 4).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [mcontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K' W' | K |] eqn:Hs; try discriminate.
  assert (HK : goodB K) by (apply (sweepE_goodB_aux (length W) W (le_n _) [3] K ltac:(cbn; lia) Hs)).
  destruct T; cbn [mend] in H; try discriminate.
  - destruct g as [|[|[|[|g]]]]; try discriminate.
    + destruct K as [|[|m] K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
      split; [|auto]. destruct K' as [|u K'].
      * cbn in Hw. inversion Hw; subst. right; left. destruct m; [cbn in HK; lia|]. eexists; reflexivity.
      * refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac].
    + destruct K as [|[|[|[|m]]] K']; try discriminate.
      * destruct K' as [|s K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]]. split; [|auto].
        refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac].
      * apply omap3_inv in H as [Hw [-> ->]]. split; [|auto]. destruct K' as [|u K'].
        -- cbn in Hw. inversion Hw; subst. destruct m as [|[|m]]; [right; right; eexists; reflexivity | left; reflexivity | right; left; eexists; reflexivity].
        -- refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac].
    + destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
      apply omap3_inv in H as [Hw [-> ->]]. split; [|auto].
      refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac].
  - destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    destruct g as [|[|[|[|g]]]]; cbn [v2W] in Hv; inversion Hv; subst; (split; [|auto]);
      (refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac]).
  - destruct (v2W t011 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    destruct g as [|[|[|[|g]]]]; cbn [v2W] in Hv; inversion Hv; subst; (split; [|auto]);
      (refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac]).
  - destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
    destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    assert (HK' : goodB (3 :: S s :: K')).
    { destruct K' as [|u K']; cbn in HK |- *; [lia|]. destruct HK as [_ [Hs' HK]]. repeat split; try lia. exact HK. }
    destruct g as [|[|[|[|g]]]]; cbn [v2W] in Hv; inversion Hv; subst; (split; [|auto]);
      (refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac]).
Qed.
Definition mk1 (X : list rt) (g : nat) : option (list rt * tailT * nat) :=
  match g with O => roundT (X ++ [T0; T0]) t1 | _ => mcontact X t1 g end.
Definition dq1 (g : nat) : Z := match g with O => -3 | S O => 18 | 2%nat => -9 | _ => 12 end.
Lemma goodB_end W K : sweepE [3] W = End K -> goodB K.
Proof. intro Hs. apply (sweepE_goodB_aux (length W) W (le_n _) [3] K ltac:(cbn; lia) Hs). Qed.
Theorem marker_t1 W K g l0 n r : sweepE [3] W = End (2 :: K) -> g <= 3 ->
  exists Y, mk1 (Tp :: T1 :: W) g = Some (Y, t1, 4) /\
    cfgR l0 n (Tp :: T1 :: W) (tc t1 *> [0]^^g *> mk6 *> [0]^^4 *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc t1 *> r) /\
    QT Y t1 = shiftq (dq1 g) (QT ((Tp :: T1 :: W) ++ [T0; T0]) t1) /\
    (LangA Y = true \/ (exists Y', Y = Tp :: Tp :: Y') \/ (exists Y', Y = T1 :: Y')).
Proof.
  intros Hs Hg. pose proof (end_stack W _ Hs) as HF. pose proof (goodB_end W _ Hs) as HK.
  destruct K as [|s K]; [cbn in HK; lia|].
  assert (HFs : Forall (le 2) (s :: K)) by (inversion HF; assumption).
  destruct g as [|g].
  -
    assert (HR : exists Y, roundT ((Tp :: T1 :: W) ++ [T0; T0]) t1 = Some (Y, t1, 4)).
    { cbn [app roundT]. rewrite (sweepE_app W [3] _ _ Hs). cbn [sweepE endT Nat.leb Nat.eqb].
      destruct (walk_some (3 :: 2 :: s :: K) [T1] ltac:(repeat constructor; try lia; inversion HFs; auto) eq_refl)
        as [Y HY].
      exists Y. rewrite HY. reflexivity. }
    destruct HR as [Y HR]. exists Y. split; [exact HR|]. split; [apply (t1_g0_round _ _ _ _ l0 n r HR)|].
    split; [apply (roundT_q _ _ _ _ _ HR)|].
    cbn [app roundT] in HR. rewrite (sweepE_app W [3] _ _ Hs) in HR. cbn [sweepE endT Nat.leb Nat.eqb] in HR.
    destruct (walk (3 :: 2 :: s :: K) [T1]) as [Y'|] eqn:Hw; inversion HR; subst.
    refine (walk_good _ _ _ _ _ _ Hw); [| eexists; left; reflexivity | reflexivity].
    destruct K as [|u K]; cbn in HK |- *; [lia|]. destruct HK as [_ [? HK]]. repeat split; try lia. exact HK.
  - assert (HM : exists Y, mcontact (Tp :: T1 :: W) t1 (S g) = Some (Y, t1, 4)).
    { cbn [mcontact]. rewrite Hs. cbn [mend].
      destruct g as [|[|[|g]]]; [| | |lia]; cbn [mend].
      - destruct (walk_some (s :: K) (repeat Tp 2 ++ [T1; T0; T0]) HFs eq_refl) as [Y HY]. exists Y. rewrite HY. reflexivity.
      - destruct (walk_some (3 :: 3 :: S s :: K) [T1] ltac:(repeat constructor; try lia; inversion HFs; auto) eq_refl)
          as [Y HY]. exists Y. rewrite HY. reflexivity.
      - destruct (walk_some (S s :: K) (repeat Tp 3 ++ [T1; T0; T0]) ltac:(constructor; inversion HFs; auto) eq_refl)
          as [Y HY]. exists Y. rewrite HY. reflexivity. }
    destruct HM as [Y HM]. exists Y. split; [destruct g; exact HM|].
    split; [apply (mcontact_sound _ _ _ _ _ _ l0 n r HM)|].
    split; [rewrite (mcontact_q_t1 _ _ _ _ _ HM); destruct g as [|[|[|g]]]; reflexivity|].
    apply (mcontact_lang _ _ _ _ _ _ HM).
Qed.
Lemma cfgR_is_cfgr_w l0 n X r : cfgR l0 n X r = lin3w_wipe.cfgr l0 n X r.
Proof. reflexivity. Qed.
End lin3c3_marker.

Module lin3w_cells.
Import lin3r_rules.
Lemma c_ovf_pp : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;0] *> r -[tm]->+ l <* <[1] {{C}}> [1;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_death_100_e : forall l r, l <* <[1;1;0;0] {{C}}> [1;0;0;1;1;1;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->+ l {{C}}> [1;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_death_100_1 : forall l r, l <* <[1;1;0;0] {{C}}> [1;0;0;1;1;1;1;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->+ l {{C}}> [1;0;0;0;0;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_leftend_P : forall r, 0inf {{C}}> [1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0] *> r -[tm]->+ 0inf <* <[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;0;0] {{C}}> [1;0;0;0;1;1;1;1;1;1;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;1;1;0;0;1;1;1;0;1;1;1;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros r. es' & r. Qed.
End lin3w_cells.

Module lin3w_episodes.
Import lin3r_rules lin3r_round lin3w_cells lin3w_wipe.
Lemma zeros_snoc' m (x : side) : [0]^^m *> 0 >> x = 0 >> [0]^^m *> x.
Proof. apply zeros_snoc. Qed.
Lemma rs_rep_nil m r : rs (repeat Tp m) r = [0]^^m *> r.
Proof. rewrite <- (app_nil_r (repeat Tp m)), rs_repP. reflexivity. Qed.
Theorem ovf_pp_wipe l K n Y' r :
  cfgr (ls l K) n (Tp :: Tp :: T1 :: Y') r -[tm]->+ CHr l K (repeat Tp (S n)) ([1;1;1;1;1;1;1] *> rs Y' r).
Proof.
  unfold cfgr, CHr, base. cbn [ls rs rc].
  eapply progress_evstep_trans.
  - apply (c_ovf_pp ([1]^^n *> ls l K) ([1;1;1] *> rs Y' r)).
  - change ([1] *> [1]^^n *> ls l K) with (ls l K <* [1]^^(S n)).
    eapply evstep_trans.
    + apply (wipe_ev (S n) (ls l K) ([0;1;1;1;1] *> [1;1;1] *> rs Y' r)).
    + rewrite rs_rep_nil.
      replace ([1] *> [0]^^(S n) *> [0;1;1;1;1] *> [1;1;1] *> rs Y' r)
        with ([1;0] *> [0]^^(S n) *> [1;1;1;1;1;1;1] *> rs Y' r)
        by (change ([0;1;1;1;1] *> [1;1;1] *> rs Y' r) with (0 >> [1;1;1;1;1;1;1] *> rs Y' r);
            rewrite zeros_snoc'; reflexivity).
      apply evstep_refl.
Qed.
Lemma death_generic l K n IN D r :
  (forall l' r', l' <* <[1;1;0;0] {{C}}> IN *> r' -[tm]->+ l' {{C}}> ([1;0;0;0;0;0] ++ D) *> r') ->
  ls l K <* [1]^^(2 + n) <* [0;0] {{C}}> IN *> r -[tm]->+ CHr l K (repeat Tp (4 + n)) (D *> r).
Proof.
  intro Hc. eapply progress_evstep_trans.
  - apply (Hc ([1]^^n *> ls l K) r).
  - eapply evstep_trans.
    + apply (wipe_ev n (ls l K) ([0;0;0;0;0] *> D *> r)).
    + unfold CHr. rewrite rs_rep_nil.
      replace ([1] *> [0]^^n *> [0;0;0;0;0] *> D *> r) with ([1;0] *> [0]^^(4 + n) *> D *> r).
      * apply evstep_refl.
      * change ([0;0;0;0;0] *> D *> r) with (0 >> 0 >> 0 >> 0 >> 0 >> D *> r).
        rewrite !zeros_snoc'. reflexivity.
Qed.
Theorem death_100_e l K n r : cfgr (ls l K) (2 + n) [T1;T0;T0] ([0;0;0;0] *> r) -[tm]->+
  CHr l K (repeat Tp (4 + n)) ([1;1;1;1;1;1;0;1;1;1;1;1;1;1] *> r).
Proof. exact (death_generic l K n [1;0;0;1;1;1;1;1;1;1;1;1;0;0;0;0] [1;1;1;1;1;1;0;1;1;1;1;1;1;1] r (fun l' r' => c_death_100_e l' r')). Qed.
Theorem death_100_1 l K n r : cfgr (ls l K) (2 + n) [T1;T0;T0] ([1;0;0;0;0] *> r) -[tm]->+
  CHr l K (repeat Tp (4 + n)) ([1;1;1;1;1;1;1;1;1;1;1;1;0;1;1] *> r).
Proof. exact (death_generic l K n [1;0;0;1;1;1;1;1;1;1;1;1;1;0;0;0;0] [1;1;1;1;1;1;1;1;1;1;1;1;0;1;1] r (fun l' r' => c_death_100_1 l' r')). Qed.
Definition XP : list rt := [Tp;T1;T0;T1;T0;T1;T1;T1;T0;T0;T1;T0;T0;T0;T1;T0;T1;T1;T1;T1;T0;Tp;T1;T1;T0;T1;Tp;T1;T1;Tp;T1;T0;T0].
Theorem leftend_P g r :
  CHr 0inf [] (repeat Tp (219 + g)) r -[tm]->+ cfgr 0inf 156 XP ([1] *> [0]^^g *> r).
Proof.
  unfold CHr, cfgr, base. rewrite rs_rep_nil.
  replace ([0]^^(219 + g) *> r) with ([0]^^219 *> [0]^^g *> r)
    by (rewrite <- Str_app_assoc, <- lpow_add; reflexivity).
  apply c_leftend_P.
Qed.
Definition fw (K : list nat) (W : list rt) := fold_left (fun W t => wstep t W) K W.
Lemma fw_snoc K t W : fw (K ++ [t]) W = wstep t (fw K W).
Proof. unfold fw. rewrite fold_left_app. reflexivity. Qed.
Theorem stack_to_leftend_P K t W r : Forall (le 2) K -> startsPO' W = true -> 221 <= t ->
  CHr 0inf (K ++ [t]) W r -[tm]->+
  cfgr 0inf 156 XP ([1] *> [0]^^(t - 221) *> rs (T1 :: tl0 (fw K W)) r).
Proof.
  intros HK HW Ht.
  eapply evstep_progress_trans.
  - apply resume_leftend; [apply Forall_app; split; [exact HK | constructor; [lia | constructor]] | exact HW].
  - fold (fw (K ++ [t]) W). rewrite fw_snoc. unfold wstep.
    replace (t - 2) with (219 + (t - 221)) by lia.
    unfold CHr. rewrite rs_repP. rewrite <- rs_rep_nil.
    change (rs (repeat Tp (219 + (t - 221))) (rs (T1 :: tl0 (fw K W)) r))
      with (rs (repeat Tp (219 + (t - 221))) (rs (T1 :: tl0 (fw K W)) r)).
    apply (leftend_P (t - 221) (rs (T1 :: tl0 (fw K W)) r)).
Qed.
End lin3w_episodes.

Module lin3e25_far2.
Import lin3b2_rle.
Local Open Scope N_scope.
Definition Xfar : list run := [(S1, 7); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 6); (S0, 1); (S1, 0xf); (S0, 1); (S1, 3); (S0, 1); (S1, 9); (S0, 1); (S1, 6); (S0, 1); (S1, 3); (S0, 1); (S1, 3); (S0, 1); (S1, 7)].
End lin3e25_far2.
