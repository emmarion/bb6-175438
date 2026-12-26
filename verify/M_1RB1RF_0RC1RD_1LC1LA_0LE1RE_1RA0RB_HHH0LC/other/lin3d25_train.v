From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_comp lin3d25_comp.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Fixpoint trainR (Hs : list nat) (r : side) : side :=
  match Hs with [] => r | H :: Hs' => mk6 *> [S0]^^H *> trainR Hs' r end.
Definition stepm (P : nat) (e : Z) (H : nat) : Z := nextm P e 0 (Z.of_nat H).
Lemma stepm_eq P e H : stepm P e H = (4 * e + (Z.of_nat H - 2 ^ muZ P) + cA P)%Z.
Proof. unfold stepm, nextm. change (gterm 0) with 0%Z. lia. Qed.
Fixpoint TrainOK (P : nat) (e : Z) (Hs : list nat) : Prop :=
  match Hs with
  | [] => True
  | H :: Hs' => (e <= - Tthr P)%Z /\ Z.even e = true /\ (0 <= stepm P e H + Uout P)%Z /\ TrainOK P (stepm P e H) Hs'
  end.
Definition Kturn (P : nat) : Z := (2 ^ muZ P - delta P)%Z.
