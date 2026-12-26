From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s14_lmove lin3s19_end lin3e47_frame lin3c6_eng lin3c7_child lin3c7_cross lin3c7_place.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition entF (j : N) : lsmac :=
  if (j =? 336)%N then fo (childLRD 4)
  else if ((1000000 <=? j) && (j <? 2000000))%N then fo (evm crossMoveL)
  else if ((5000000 <=? j) && (j <? 6000000))%N then fo (evm placeMoveSW)
  else if (j =? 407)%N then orF (entS 407) (entS 1407)
  else noneL.
Lemma entF_sound j : LSound (entF j).
Proof.
  unfold entF. repeat match goal with |- LSound (if ?b then _ else _) => destruct b end; try apply fo_sound.
  - apply childLRD_sound.
  - apply evm_sound. exact crossMoveL_sound.
  - apply evm_sound. exact placeMoveSW_sound.
  - apply orF_sound; apply entS_sound.
  - exact noneL_sound.
Qed.
Definition entS7 (j : N) : lsmac := fun x => match entF j x with Some r => Some r | None => entS j x end.
Lemma entS7_sound j : LSound (entS7 j).
Proof. intros x y k. unfold entS7. destruct (entF j x) as [r|] eqn:E; [|apply entS_sound]. intro H. injection H as ->. exact (entF_sound j _ _ _ E). Qed.
