From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules lin3w_wipe.
From Coq Require Import List Arith Lia NArith PArith.
Import ListNotations.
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
