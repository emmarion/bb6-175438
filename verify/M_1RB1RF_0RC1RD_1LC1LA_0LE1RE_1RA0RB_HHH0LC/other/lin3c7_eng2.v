From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s14_lmove lin3s19_end lin3e47_frame lin3c6_eng lin3c7_eng lin3c7_fin lin3c7_iter lin3c7_abs.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition entG (j : N) : lsmac :=
  if (j =? 418)%N then e418H
  else if (j =? 437)%N then e437H
  else if (j =? 407)%N then orF e407H2 (entS 1407)
  else noneL.
Lemma entG_sound j : LSound (entG j).
Proof.
  unfold entG. repeat match goal with |- LSound (if ?b then _ else _) => destruct b end.
  - exact e418H_sound.
  - exact e437H_sound.
  - apply orF_sound; [exact e407H2_sound|apply entS_sound].
  - exact noneL_sound.
Qed.
Definition entS8 (j : N) : lsmac := fun x => match entG j x with Some r => Some r | None => entS7 j x end.
Lemma entS8_sound j : LSound (entS8 j).
Proof. intros x y k. unfold entS8. destruct (entG j x) as [r|] eqn:E; [|apply entS7_sound]. intro H. injection H as ->. exact (entG_sound j _ _ _ E). Qed.
