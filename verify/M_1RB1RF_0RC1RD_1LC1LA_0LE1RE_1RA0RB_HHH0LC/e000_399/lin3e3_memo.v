From BusyCoq Require BB62.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s4_sim.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Record ecert : Type := ECert {
  eq_ : Q; eL : list run; es : Sym; eW : list run; eg : N;
  eq' : Q; eL' : list run; es' : Sym; eW' : list run; eg' : N; ek : N }.
Definition q_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Lemma q_eqb_true a b : q_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Definition run_eqb (x y : run) : bool := (sym_eqb (fst x) (fst y) && N.eqb (snd x) (snd y))%bool.
Lemma run_eqb_true x y : run_eqb x y = true -> x = y.
Proof.
  destruct x as [b n], y as [b' n']. unfold run_eqb. cbn [fst snd].
  destruct (sym_eqb b b') eqn:E1; [|discriminate]. intro H. apply N.eqb_eq in H. apply sym_eqb_true in E1. congruence.
Qed.
Fixpoint runs_eqb (x y : list run) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => (run_eqb a b && runs_eqb x' y')%bool
  | _, _ => false
  end.
Lemma runs_eqb_true x : forall y, runs_eqb x y = true -> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y] H; cbn in H; try discriminate; [reflexivity|].
  destruct (run_eqb a b) eqn:Hm; [|discriminate]. rewrite (run_eqb_true _ _ Hm), (IH _ H). reflexivity.
Qed.
Fixpoint stripW (W R : list run) : option (N * list run) :=
  match W, R with
  | [], (S0, G) :: rest => Some (G, rest)
  | a :: W', b :: R' => if run_eqb a b then stripW W' R' else None
  | _, _ => None
  end.
Lemma stripW_spec W : forall R G rest, stripW W R = Some (G, rest) -> R = W ++ (S0, G) :: rest.
Proof.
  induction W as [|a W IH]; intros R G rest H.
  - destruct R as [|[[] G'] R']; cbn in H; try discriminate. injection H as <- <-. reflexivity.
  - destruct R as [|b R']; cbn in H; [discriminate|].
    destruct (run_eqb a b) eqn:Hm; [|discriminate]. rewrite (run_eqb_true _ _ Hm), (IH _ _ _ H). reflexivity.
Qed.
Definition try_memoE (e : ecert) : mac := fun c =>
  let '(q, LL, s, RR) := c in
  if (q_eqb q (eq_ e) && sym_eqb s (es e) && runs_eqb LL (eL e))%bool then
    match stripW (eW e) RR with
    | Some (G, rest) =>
      if N.leb (eg e) G then Some ((eq' e, eL' e, es' e, eW' e ++ (S0, (eg' e + (G - eg e))%N) :: rest), ek e)
      else None
    | None => None
    end
  else None.
Lemma den_split W g h rest : den (W ++ (S0, g) :: (S0, h) :: rest) 0inf = den (W ++ (S0, (g + h)%N) :: rest) 0inf.
Proof.
  rewrite !den_app. f_equal. cbn [den]. rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Fixpoint memoL (es0 : list ecert) : mac := fun c =>
  match es0 with
  | [] => None
  | e :: es' => match try_memoE e c with Some r => Some r | None => memoL es' c end
  end.
