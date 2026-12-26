From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Definition CanonC (P : nat) (e : Z) : Prop :=
  forall s, 1 <= s <= 2 * Lp P -> (0 <= UO P t1 s + e < 4)%Z ->
    roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
    exists s2, s2 <= 2 * Lp (S P) /\
      mk1 (enc (phiO P s)) (Z.to_nat (UO P t1 s + e)) = Some (enc (phiO (S P) s2), t1, 4).
Definition cstep (P : nat) (e : Z) (H : nat) : Z := (4 * e + Z.of_nat H - beta (FO P t1))%Z.
Fixpoint ClimbOK (P : nat) (e : Z) (Hs : list nat) : Prop :=
  match Hs with
  | [] => True
  | H :: Hs' => (e < 0)%Z /\ Z.even e = true /\ CanonC P e /\ 4 <= H /\ ClimbOK (S P) (cstep P e H) Hs'
  end.
Fixpoint clast (P : nat) (e : Z) (Hs : list nat) : Z :=
  match Hs with [] => e | H :: Hs' => clast (S P) (cstep P e H) Hs' end.
