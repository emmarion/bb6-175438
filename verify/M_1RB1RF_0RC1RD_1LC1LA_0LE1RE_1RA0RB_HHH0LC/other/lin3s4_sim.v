From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3e1b_sim9.
From Coq Require Import List Arith Lia NArith PArith ZArith Bool.
Import ListNotations.
Definition mac := rcfg -> option (rcfg * N).
Definition MSound (f : mac) : Prop := forall c c' k, f c = Some (c', k) -> LB (denote c) (denote c') k.
Fixpoint firstM (ms : list mac) (i : nat) (c : rcfg) : option (nat * (rcfg * N)) :=
  match ms with
  | [] => None
  | f :: ms' => match f c with Some r => Some (i, r) | None => firstM ms' (S i) c end
  end.
Lemma msound_first ms : Forall MSound ms -> forall i c j c' k, firstM ms i c = Some (j, (c', k)) -> LB (denote c) (denote c') k.
Proof.
  induction ms as [|f ms IH]; intros HF i c j c' k H; cbn [firstM] in H; [discriminate|].
  inversion HF as [|x y Hf HF']; subst.
  destruct (f c) as [[c1 k1]|] eqn:E.
  - injection H as _ <- <-. exact (Hf _ _ _ E).
  - exact (IH HF' _ _ _ _ _ H).
Qed.
Definition moveL (ms : list mac) (c : rcfg) : option (nat * (rcfg * N)) :=
  match firstM ms 0 c with
  | Some r => Some r
  | None => match move9 c with Some r => Some (99, r) | None => None end
  end.
Lemma moveL_sound ms : Forall MSound ms -> forall c j c' k, moveL ms c = Some (j, (c', k)) -> LB (denote c) (denote c') k.
Proof.
  intros HF c j c' k. unfold moveL.
  destruct (firstM ms 0 c) as [[i [c1 k1]]|] eqn:E.
  - intro H. injection H as <- <- <-. exact (msound_first ms HF 0 c i c1 k1 E).
  - destruct (move9 c) as [[c1 k1]|] eqn:E9; [|discriminate].
    intro H. injection H as <- <- <-. exact (move9_sound _ _ _ E9).
Qed.
