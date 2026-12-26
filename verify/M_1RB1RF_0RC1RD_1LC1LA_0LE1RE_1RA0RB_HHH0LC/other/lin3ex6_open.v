From L3 Require lin3x21_open.
From Coq Require Import Arith Lia.
Definition openReady (ka:nat) : Prop := (74<ka)%nat -> (ka mod 4=1)%nat -> lin3x21_open.openTest ka=true.
Lemma ready_of ka : lin3x21_open.openTest ka=true -> openReady ka.
Proof. intros H _ _. exact H. Qed.
