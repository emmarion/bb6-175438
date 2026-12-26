From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_comp lin3d25_train.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
From L3 Require Import lin3d44_partial.
Local Open Scope nat_scope.
Fixpoint dsc (P j : nat) (y : Z) : Z :=
  match j with 0 => y | S j' => dsc P j' (y - Kturn (P + j'))%Z end.
Fixpoint DescOK (P j : nat) (y : Z) : Prop :=
  match j with
  | 0 => True
  | S j' => (0 <= y - Kturn (P + j') + Uout (P + j'))%Z /\ DescOK P j' (y - Kturn (P + j'))%Z
  end.
Lemma dsc_S P j y : dsc P (S j) y = dsc P j (y - Kturn (P + j))%Z.
Proof. reflexivity. Qed.
