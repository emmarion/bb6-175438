From BusyCoq Require Import Individual62.
From L3 Require Import lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3e4_loc lin3e5_bloc.
From Coq Require Import List NArith.
Import ListNotations.
Definition liftW (f : mac) : smac := fun sc => let '(c, Z) := sc in
  match f c with Some (c', k) => Some ((c', Z), k) | None => None end.
Theorem liftW_sound f : WLoc f -> SMSound (liftW f).
Proof.
  intros Hf [c Z] [c' Z'] k. cbn [liftW]. destruct (f c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <-. exact (Hf _ _ _ E (matI Z)).
Qed.
Definition liftB (f : mac) : lsmac := fun x => let '((c, Z), ZL) := x in
  match f c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end.
Theorem liftB_sound f : BLoc f -> LSound (liftB f).
Proof.
  intros Hf [[c Z] ZL] [[c' Z'] ZL'] k. cbn [liftB]. destruct (f c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-.
  pose proof (Hf _ _ _ E (matI Z) (matL ZL)) as H1.
  destruct c as [[[q LL] s] RR], c1 as [[[q1 LL1] s1] RR1].
  cbn [sdenL sden appL appR appLc] in *. exact H1.
Qed.
