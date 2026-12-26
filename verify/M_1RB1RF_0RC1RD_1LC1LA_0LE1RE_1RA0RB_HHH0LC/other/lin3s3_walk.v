From BusyCoq Require BB62.
From L3 Require lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3s3_ret.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint parseToks (fuel : nat) (LL : list run) : list N * list run :=
  match fuel with
  | O => ([], LL)
  | S f =>
    match LL with
    | (S0, o) :: (S1, t) :: L' =>
      if (N.eqb o 1 && N.leb 2 t)%bool then let '(Tk, Lr) := parseToks f L' in (t :: Tk, Lr) else ([], LL)
    | _ => ([], LL)
    end
  end.
Lemma parseToks_spec fuel : forall LL Tk Lr, parseToks fuel LL = (Tk, Lr) ->
  LL = stackN Tk ++ Lr /\ Forall (le 2) (map N.to_nat Tk).
Proof.
  induction fuel as [|f IH]; intros LL Tk Lr H; cbn [parseToks] in H.
  - injection H as <- <-. split; [reflexivity|constructor].
  - destruct LL as [|[[] o] [|[[] t] L']]; try (injection H as <- <-; split; [reflexivity|constructor]).
    destruct (N.eqb o 1 && N.leb 2 t)%bool eqn:E; [|injection H as <- <-; split; [reflexivity|constructor]].
    apply andb_prop in E as [E1 E2]. apply N.eqb_eq in E1. apply N.leb_le in E2. subst o.
    destruct (parseToks f L') as [Tk' Lr'] eqn:E3. injection H as <- <-.
    destruct (IH _ _ _ E3) as [-> HF]. split; [reflexivity|]. cbn [map]. constructor; [lia|exact HF].
Qed.
Lemma walk2_all K W : Forall (le 2) K -> lin3w_wipe.walk2 K W = ([], lin3w_episodes.fw K W).
Proof.
  revert W. induction K as [|t K IH]; intros W HF; [reflexivity|].
  inversion HF as [|x y Ht HF']; subst. cbn [lin3w_wipe.walk2].
  replace (2 <=? t) with true by (symmetry; apply Nat.leb_le; exact Ht). apply IH, HF'.
Qed.
